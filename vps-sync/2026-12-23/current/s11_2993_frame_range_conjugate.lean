import Mathlib

namespace Q473.FrameRange2993

-- Verbatim correspondence with Q473.Summand2993 in 1075:2
-- s11_2993_summand_class_union.lean SHA256 5b43b578107aac097b1d15952b59fbf34a8d14791450e100a11413c4b82dee00
-- L 6, LatticeAut 7, Big 8, Small 9, Frame 12–18, Equivalent 57–58, Conjugate 60–61.
variable (p : ℕ) [Fact p.Prime] (g : ℕ)
abbrev L (n : ℕ) := Fin n → ℤ_[p]
abbrev LatticeAut (n : ℕ) := L p n ≃ₗ[ℤ_[p]] L p n
abbrev Big := LatticeAut p (16 * g)
abbrev Small := LatticeAut p (2 * g)

/-- A choice of coordinates on a split summand, including the equivariant retraction. -/
structure Frame (H : Subgroup (Big p g)) where
  j : L p (2*g) →ₗ[ℤ_[p]] L p (16*g)
  q : L p (16*g) →ₗ[ℤ_[p]] L p (2*g)
  act : H →* Small p g
  split : ∀ x, q (j x) = x
  inj_eq : ∀ (h : H) x, j (act h x) = h.val (j x)
  proj_eq : ∀ (h : H) x, q (h.val x) = act h (q x)

variable {p g} {H D : Subgroup (Big p g)}
def Equivalent (s t : Frame p g H) : Prop :=
  ∃ e : Small p g, ∀ h x, e (s.act h x) = t.act h (e x)

def Conjugate (A B : Subgroup (Small p g)) : Prop :=
  ∃ e : Small p g, ∀ x : Small p g, x ∈ A ↔ e * x * e⁻¹ ∈ B

-- Begin proof for Q473.Summand2993
theorem frame_range_conjugate (s t : Frame p g H) (hst : Equivalent s t) :
    Conjugate s.act.range t.act.range := by
  obtain ⟨e, he⟩ := hst
  have eqn (h : H) : e * s.act h * e⁻¹ = t.act h := by
    have intertwine : e * s.act h = t.act h * e := by
      apply LinearEquiv.ext
      intro y
      exact he h y
    rw [intertwine, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨e, ?_⟩
  intro x
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, (eqn h).symm⟩
  · rintro ⟨h, hx⟩
    exact ⟨h, mul_left_cancel (mul_right_cancel ((eqn h).trans hx))⟩
-- End proof

end Q473.FrameRange2993
