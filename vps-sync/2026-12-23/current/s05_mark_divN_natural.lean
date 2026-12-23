import Mathlib

namespace Q473.Mark.DivNNatural

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (L : AddSubgroup V) (F : V →ₗ[ℚ] V)

noncomputable def induced (h : ∀ x ∈ L, F x ∈ L) : V ⧸ L →+ V ⧸ L :=
  QuotientAddGroup.map L L F.toAddMonoidHom (fun x hx => h x hx)

theorem preserves_torsion (h : ∀ x ∈ L, F x ∈ L) (N : ℕ)
    (x : V ⧸ L) (hx : N • x = 0) : N • induced L F h x = 0 := by
  rw [← map_nsmul, hx, map_zero]

theorem divN_natural (h : ∀ x ∈ L, F x ∈ L) (N : ℕ) (x : V) :
    induced L F h (QuotientAddGroup.mk' L ((N : ℚ)⁻¹ • x)) =
      QuotientAddGroup.mk' L ((N : ℚ)⁻¹ • F x) := by
  change QuotientAddGroup.mk' L (F ((N : ℚ)⁻¹ • x)) = _
  rw [map_smul]

end Q473.Mark.DivNNatural
