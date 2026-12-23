import Mathlib

namespace Q473.Atlas1224

variable {X B C G : Type*}
  (valid : X → Prop) (chart : C → B → Prop)
  (invertible : G → Prop) (matchesAt : X → C → B → G → Prop)

def represents (x : X) (b : B) : Prop :=
  ∃ c g, chart c b ∧ invertible g ∧ matchesAt x c b g

local notation "Rep" => represents chart invertible matchesAt

def missing : Prop := ∃ x, valid x ∧ ¬ ∃ b, Rep x b

def collision : Prop :=
  ∃ x, valid x ∧ ∃ b b', Rep x b ∧ Rep x b' ∧ b ≠ b'

/-- Chart and matrix witnesses need not be unique on overlaps. -/
theorem criterion :
    (∀ x, valid x → ∃! b, Rep x b) ↔
      ¬ missing valid chart invertible matchesAt ∧
      ¬ collision valid chart invertible matchesAt := by
  constructor
  · intro h
    constructor
    · rintro ⟨x, hx, none⟩
      exact none (h x hx).exists
    · rintro ⟨x, hx, b, b', hb, hb', ne⟩
      exact ne ((h x hx).unique hb hb')
  · rintro ⟨cover, sep⟩ x hx
    have ex : ∃ b, Rep x b := by
      by_contra hn
      exact cover ⟨x, hx, hn⟩
    obtain ⟨b, hb⟩ := ex
    refine ⟨b, hb, ?_⟩
    intro y hy
    by_contra ne
    exact sep ⟨x, hx, y, b, hy, hb, ne⟩

/-- The two decisions are supplied by elimination of the two closed
counterexample formulas. -/
def test (miss : Decidable (missing valid chart invertible matchesAt))
    (dup : Decidable (collision valid chart invertible matchesAt)) :
    Decidable (∀ x, valid x → ∃! b, Rep x b) :=
  match miss, dup with
  | .isTrue h, _ => .isFalse fun ok =>
      ((criterion valid chart invertible matchesAt).mp ok).1 h
  | .isFalse _, .isTrue h => .isFalse fun ok =>
      ((criterion valid chart invertible matchesAt).mp ok).2 h
  | .isFalse h, .isFalse k =>
      .isTrue ((criterion valid chart invertible matchesAt).mpr ⟨h, k⟩)

end Q473.Atlas1224
