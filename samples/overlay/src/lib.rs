#![forbid(unsafe_code)]
::iso_primitives::checked_module!(mod kernel);
pub use kernel::{final_view, safe, At, Mode, Rule, Visible};

/// Holding the borrow ties the approved order to the list observed by the executor.
pub struct Prepared<'a> {
    ordered: &'a [Rule],
}
pub fn prepare(rules: &[Rule]) -> Option<Prepared<'_>> {
    if safe(rules) {
        Some(Prepared { ordered: rules })
    } else {
        None
    }
}
impl Prepared<'_> {
    pub fn rules(&self) -> &[Rule] {
        self.ordered
    }
}
