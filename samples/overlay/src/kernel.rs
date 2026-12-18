#[derive(Clone, Copy)]
pub enum At { Parent, Protected }

#[derive(Clone, Copy)]
pub enum Mode { ReadOnly, ReadWrite }

pub struct Rule { pub at: At, pub mode: Mode }
pub struct Visible { pub parent: Mode, pub protected: Mode }

fn layer(state: Visible, entry: &Rule) -> Visible {
    match (*entry).at {
        At::Parent => Visible { parent: (*entry).mode, protected: (*entry).mode },
        At::Protected => Visible { parent: state.parent, protected: (*entry).mode },
    }
}

pub fn final_view(rules: &[Rule]) -> Visible {
    let initial: Visible = Visible { parent: Mode::ReadOnly, protected: Mode::ReadOnly };
    ::iso_primitives::fold_slice(rules, initial, layer)
}

pub fn safe(rules: &[Rule]) -> bool {
    let visible: Visible = final_view(rules);
    match visible.protected {
        Mode::ReadOnly => true,
        Mode::ReadWrite => false,
    }
}
