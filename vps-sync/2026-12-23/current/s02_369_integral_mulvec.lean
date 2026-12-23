import Mathlib

namespace Q473.Integral369
open scoped Matrix

theorem mulVec_mem {ℓ : ℕ} [Fact ℓ.Prime] {I : Type*} [Fintype I]
    (A : Matrix I I ℚ_[ℓ]) (L : Submodule ℤ_[ℓ] (I → ℚ_[ℓ]))
    (hA : ∀ j, (fun i => A i j) ∈ L)
    (c : I → ℚ_[ℓ]) (hc : ∀ j, ‖c j‖ ≤ 1) :
    A *ᵥ c ∈ L := by
  let d : I → ℤ_[ℓ] := fun j => ⟨c j, hc j⟩
  have e : A *ᵥ c = ∑ j, d j • (fun i => A i j) := by
    funext i
    rw [Finset.sum_apply]
    change (∑ j, A i j * c j) = _
    apply Finset.sum_congr rfl
    intro j _
    change A i j * c j = d j • A i j
    rw [Algebra.smul_def, PadicInt.algebraMap_apply]
    exact mul_comm _ _
  rw [e]
  exact L.sum_mem fun j _ => L.smul_mem (d j) (hA j)

end Q473.Integral369
