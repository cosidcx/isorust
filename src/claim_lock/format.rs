use super::*;
use std::fmt::Write as _;

pub(super) const FORMAT: &str = "IsoRust claims v1";

// Preserve a conservative identity for custom version strings. The official distribution
// has the same kernel revision across host triples and build configurations.
pub(super) fn header(version: &str) -> String {
    let fields = version
        .strip_prefix("Lean (version ")
        .and_then(|s| s.strip_suffix(')'));
    if let Some(mut fields) = fields.map(|s| s.split(',').map(str::trim)) {
        let release = fields.next().unwrap_or_default();
        if let Some(commit) = fields.find_map(|s| s.strip_prefix("commit ")) {
            if commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_hexdigit()) {
                return format!("{FORMAT}\tLean {release} {commit}");
            }
        }
    }
    format!("{FORMAT}\t{version}")
}

pub(super) fn json(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => write!(out, "\\u{:04x}", u32::from(c)).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

// Length framing keeps names, version strings and arbitrary file contents unambiguous.
pub(super) fn digest(parts: &[&str]) -> String {
    let mut encoded = Vec::new();
    for s in parts {
        encoded.extend_from_slice(&(s.len() as u64).to_be_bytes());
        encoded.extend_from_slice(s.as_bytes());
    }
    sha256(&encoded)
}

#[derive(Clone, PartialEq, Eq)]
struct Row {
    core: String,
    text: String,
}

#[derive(Default)]
pub(super) struct Claim {
    rows: BTreeMap<String, Row>,
}

impl Claim {
    pub(super) fn unresolved(&self) -> Option<&str> {
        self.rows
            .keys()
            .find(|key| {
                key.starts_with("\"unresolved source ")
                    || key.starts_with("\"unavailable declaration ")
            })
            .map(String::as_str)
    }

    fn add(&mut self, key: &str, core: String, text: &str) -> io::Result<()> {
        if !key.starts_with('"')
            || !key.ends_with('"')
            || text.is_empty()
            || self.rows.contains_key(key)
        {
            return Err(bad("invalid or duplicate claim lock row"));
        }
        self.rows.insert(
            key.into(),
            Row {
                core,
                text: text.into(),
            },
        );
        Ok(())
    }

    pub(super) fn from_inspector(mut input: &str) -> io::Result<Self> {
        let mut result = Self::default();
        while !input.is_empty() {
            let (header, tail) = input
                .split_once('\n')
                .ok_or_else(|| bad("incomplete inspector row"))?;
            let [key, expr, len] = fields(header)?;
            let len = len
                .parse()
                .map_err(|_| bad("invalid inspector text length"))?;
            let (text, rest) = tail
                .split_at_checked(len)
                .ok_or_else(|| bad("incomplete inspector text"))?;
            input = rest
                .strip_prefix('\n')
                .ok_or_else(|| bad("invalid inspector row separator"))?;
            result.add(key, sha256(expr.as_bytes()), text)?;
        }
        result.require_proposition()?;
        Ok(result)
    }

    fn require_proposition(&self) -> io::Result<()> {
        self.rows
            .contains_key("\"proposition\"")
            .then_some(())
            .ok_or_else(|| bad("missing proposition in claim lock"))
    }

    fn hashes(&self, header: &str, name: &str) -> (String, String) {
        let mut cores = vec![header, name];
        let mut views = Vec::new();
        for (key, row) in &self.rows {
            cores.extend([key.as_str(), &row.core]);
            views.extend([key.as_str(), row.text.as_str()]);
        }
        let core = digest(&cores);
        views.push(&core);
        let text = digest(&views);
        (core, text)
    }
}

fn fields<const N: usize>(line: &str) -> io::Result<[&str; N]> {
    line.split('\t')
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| bad("malformed claim lock row"))
}

fn hex(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

pub(super) struct Lock {
    pub header: String,
    pub claims: BTreeMap<String, Claim>,
}

impl Lock {
    pub(super) fn fingerprint(&self, name: &str) -> String {
        self.claims[name].hashes(&self.header, name).0
    }

    pub(super) fn render(&self) -> String {
        let mut s = format!("{}\n", self.header);
        for (name, claim) in &self.claims {
            let (core, view) = claim.hashes(&self.header, name);
            writeln!(s, "\nclaim\t{name}\t{core}\t{view}").unwrap();
            let proposition = "\"proposition\"";
            for key in std::iter::once(proposition).chain(
                claim
                    .rows
                    .keys()
                    .map(String::as_str)
                    .filter(|k| *k != proposition),
            ) {
                let row = &claim.rows[key];
                writeln!(s, "  {key}\t{}", row.core).unwrap();
                for line in row.text.split('\n') {
                    writeln!(s, "    {line}").unwrap();
                }
            }
        }
        s
    }

    pub(super) fn parse(input: &str) -> io::Result<Self> {
        let input = input.replace("\r\n", "\n");
        let mut groups = input.trim_end_matches('\n').split("\n\n");
        let header = groups.next().unwrap_or_default();
        if !header.starts_with(&format!("{FORMAT}\t")) || header.contains('\n') {
            return Err(bad("unsupported or malformed IsoRust claim lock header"));
        }
        let mut claims = BTreeMap::new();
        for group in groups {
            let mut lines = group.lines();
            let [marker, name, core, view] = fields(lines.next().unwrap_or_default())?;
            if marker != "claim" || !hex(core) || !hex(view) || name.is_empty() {
                return Err(bad("malformed claim lock entry"));
            }
            let mut c = Claim::default();
            let mut lines = lines.peekable();
            while let Some(line) = lines.next() {
                let [label, sha] = fields(
                    line.strip_prefix("  ")
                        .ok_or_else(|| bad("invalid claim lock indentation"))?,
                )?;
                if !hex(sha) {
                    return Err(bad("malformed claim dependency fingerprint"));
                }
                let mut text = Vec::new();
                while let Some(line) = lines.next_if(|s| s.starts_with("    ")) {
                    text.push(&line[4..]);
                }
                c.add(label, sha.into(), &text.join("\n"))?;
            }
            c.require_proposition()?;
            let computed = c.hashes(header, name);
            if computed.0 != core || computed.1 != view {
                return Err(bad(format!(
                    "claim lock text/fingerprint mismatch for {name}"
                )));
            }
            if claims.insert(name.into(), c).is_some() {
                return Err(bad(format!("duplicate claim lock entry {name}")));
            }
        }
        if claims.is_empty() {
            return Err(bad("empty claim lock"));
        }
        Ok(Self {
            header: header.into(),
            claims,
        })
    }

    pub(super) fn difference(&self, new: &Self) -> io::Result<String> {
        let mut diff = String::new();
        if self.header != new.header {
            writeln!(diff, "- {}\n+ {}", self.header, new.header).unwrap();
        }
        for name in self
            .claims
            .keys()
            .chain(new.claims.keys())
            .collect::<BTreeSet<_>>()
        {
            let old = self.claims.get(name);
            let fresh = new.claims.get(name);
            if let (Some(o), Some(n)) = (old, fresh) {
                if o.hashes(&self.header, name).0 == n.hashes(&new.header, name).0 {
                    if o.rows != n.rows {
                        return Err(bad(format!(
                            "claim lock text differs from the checked rendering for {name}"
                        )));
                    }
                    continue;
                }
            }
            writeln!(diff, "{name}").unwrap();
            let keys = old
                .into_iter()
                .chain(fresh)
                .flat_map(|c| c.rows.keys())
                .collect::<BTreeSet<_>>();
            for key in keys {
                let before = old.and_then(|c| c.rows.get(key));
                let after = fresh.and_then(|c| c.rows.get(key));
                if before != after {
                    for (sign, row) in [("-", before), ("+", after)] {
                        if let Some(r) = row {
                            writeln!(diff, "  {sign} {key} {} [{}]", r.text, &r.core[..12])
                                .unwrap();
                        }
                    }
                }
            }
        }
        Ok(diff)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reviewed(text: &str) -> Lock {
        let mut claim = Claim::default();
        claim
            .add("\"proposition\"", sha256(b"checked expression"), text)
            .unwrap();
        Lock {
            header: format!("{FORMAT}\tLean test"),
            claims: BTreeMap::from([("Rule.p".into(), claim)]),
        }
    }

    #[test]
    fn release_identity_travels_with_the_lean_revision() {
        let rev = "abcdef0123456789abcdef0123456789abcdef01";
        let host = |target| format!("Lean (version 4.36.0, {target}, commit {rev}, Release)");
        assert_eq!(header(&host("linux")), header(&host("darwin")));
        assert_ne!(
            header(&host("linux")),
            header(&host("linux").replace("4.36.0", "4.37.0"))
        );
    }

    #[test]
    fn validates_stored_text_against_checked_expression_even_with_a_consistent_text_checksum() {
        let checked = reviewed("∀ x,\n  P x");
        let edited = reviewed("True");
        let stored = Lock::parse(&edited.render()).unwrap();
        assert!(stored
            .difference(&checked)
            .unwrap_err()
            .to_string()
            .contains("checked rendering"));
        let crlf = checked.render().replace('\n', "\r\n");
        assert!(Lock::parse(&crlf)
            .unwrap()
            .difference(&checked)
            .unwrap()
            .is_empty());
    }
}
