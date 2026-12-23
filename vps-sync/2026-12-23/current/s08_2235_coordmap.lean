import Mathlib

namespace Q473.CE74.Coord2235

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (L : LieSubalgebra ℤ_[p] (Matrix ι ι ℤ_[p])) (v : ι → ℤ_[p]) (j : ι)

noncomputable def coord : L →ₗ[ℤ_[p]] ℤ_[p] where
  toFun X := (X.val *ᵥ v) j
  map_add' X Y := by
    change ((X.val + Y.val) *ᵥ v) j = (X.val *ᵥ v) j + (Y.val *ᵥ v) j
    simp only [Matrix.add_mulVec, Pi.add_apply]
  map_smul' c X := by
    change ((c • X.val) *ᵥ v) j = c • ((X.val *ᵥ v) j)
    simp only [Matrix.smul_mulVec, Pi.smul_apply]

theorem image_iff (D : Submodule ℤ_[p] L) (t : ℕ) :
    (¬ D.map (coord L v j) ≤ Ideal.span {(p : ℤ_[p]) ^ (t + 1)}) ↔
      ∃ X : L, X ∈ D ∧ ¬ (p : ℤ_[p]) ^ (t + 1) ∣ (X.val *ᵥ v) j := by
  constructor
  · intro hn
    by_contra h
    apply hn
    rintro _ ⟨X, hX, rfl⟩
    apply Ideal.mem_span_singleton.mpr
    exact Classical.byContradiction fun hnd => h ⟨X, hX, hnd⟩
  · rintro ⟨X, hX, hnd⟩ hle
    exact hnd (Ideal.mem_span_singleton.mp (hle (show coord L v j X ∈ D.map (coord L v j)
      from ⟨X, hX, rfl⟩)))

end Q473.CE74.Coord2235
