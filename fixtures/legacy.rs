#[derive(Clone, Copy)]
pub enum Slot {
    Etc,
    Home,
    Input,
    Output,
    Root,
    Run,
    Tmp,
    Usr,
}

enum Word {
    Empty,
    One(u8),
    Two(u8, u8),
    Three(u8, u8, u8),
    Four(u8, u8, u8, u8),
    Five(u8, u8, u8, u8, u8),
    Six(u8, u8, u8, u8, u8, u8),
    Longer,
}
enum Part {
    Skip,
    Home,
    App,
    Output,
    Run,
    Tmp,
    Other,
}
enum Place {
    Root,
    HomePrefix,
    Home,
    Output,
    Run,
    Tmp,
    Dead,
}
enum Scan {
    Start,
    Invalid,
    Live(Place, Word),
}

pub struct WriteBind(Slot);
pub struct Request {
    pub source: Slot,
    pub raw: Vec<u8>,
}

fn push(word: Word, x: u8) -> Word {
    match word {
        Word::Empty => Word::One(x),
        Word::One(a) => Word::Two(a, x),
        Word::Two(a, b) => Word::Three(a, b, x),
        Word::Three(a, b, c) => Word::Four(a, b, c, x),
        Word::Four(a, b, c, d) => Word::Five(a, b, c, d, x),
        Word::Five(a, b, c, d, e) => Word::Six(a, b, c, d, e, x),
        Word::Six(_, _, _, _, _, _) => Word::Longer,
        Word::Longer => Word::Longer,
    }
}

fn classify(word: Word) -> Part {
    match word {
        Word::Empty => Part::Skip,
        Word::One(b'.') => Part::Skip,
        Word::Three(b'a', b'p', b'p') => Part::App,
        Word::Three(b'r', b'u', b'n') => Part::Run,
        Word::Three(b't', b'm', b'p') => Part::Tmp,
        Word::Four(b'h', b'o', b'm', b'e') => Part::Home,
        Word::Six(b'o', b'u', b't', b'p', b'u', b't') => Part::Output,
        _ => Part::Other,
    }
}

fn advance(place: Place, part: Part) -> Place {
    match (place, part) {
        (p, Part::Skip) => p,
        (Place::Root, Part::Home) => Place::HomePrefix,
        (Place::HomePrefix, Part::App) => Place::Home,
        (Place::Root, Part::Output) => Place::Output,
        (Place::Root, Part::Run) => Place::Run,
        (Place::Root, Part::Tmp) => Place::Tmp,
        _ => Place::Dead,
    }
}

fn feed(state: Scan, element: &u8) -> Scan {
    let b: u8 = *element;
    match state {
        Scan::Start => match b {
            b'/' => Scan::Live(Place::Root, Word::Empty),
            _ => Scan::Invalid,
        },
        Scan::Invalid => Scan::Invalid,
        Scan::Live(place, word) => match b {
            b'/' => Scan::Live(advance(place, classify(word)), Word::Empty),
            _ => Scan::Live(place, push(word, b)),
        },
    }
}

fn authorize(source: Slot, place: Place) -> Option<WriteBind> {
    match (source, place) {
        (Slot::Home, Place::Home) => Option::Some(WriteBind(Slot::Home)),
        (Slot::Output, Place::Output) => Option::Some(WriteBind(Slot::Output)),
        (Slot::Run, Place::Run) => Option::Some(WriteBind(Slot::Run)),
        (Slot::Tmp, Place::Tmp) => Option::Some(WriteBind(Slot::Tmp)),
        _ => Option::None,
    }
}

fn finish_scan(source: Slot, state: Scan) -> Option<WriteBind> {
    match state {
        Scan::Start => Option::None,
        Scan::Invalid => Option::None,
        Scan::Live(place, word) => authorize(source, advance(place, classify(word))),
    }
}

pub fn plan_write(source: Slot, raw: &[u8]) -> Option<WriteBind> {
    let state: Scan = ::iso_primitives::fold_slice(raw, Scan::Start, feed);
    finish_scan(source, state)
}

pub fn target(token: WriteBind) -> Slot {
    match token {
        WriteBind(s) => s,
    }
}

fn row_allowed(row: &Request) -> bool {
    let raw: &[u8] = ::iso_primitives::view(&(*row).raw);
    match plan_write((*row).source, raw) {
        Option::None => false,
        Option::Some(_) => true,
    }
}

pub fn table_allowed(requests: &[Request]) -> bool {
    ::iso_primitives::all_slice(requests, row_allowed)
}
