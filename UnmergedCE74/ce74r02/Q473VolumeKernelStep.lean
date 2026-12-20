import Q473VolumeKernelIndex
import Q473VolumeReturnStep

namespace Q473Plus.Cad

theorem rayThreeKernel_cycle {ι W : Type} [Fintype ι] [AddCommGroup W]
    (ρ : Multiplicative W →* ((ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)))
    (v : W) (fin : orderOf (ρ (Multiplicative.ofAdd v)) ≠ 0)
    (x : W ⧸ rayThreeKernel ρ) :
    let e := orderOf (ρ (Multiplicative.ofAdd v))
    let f : W ⧸ rayThreeKernel ρ → W ⧸ rayThreeKernel ρ :=
      fun z => z + QuotientAddGroup.mk v
    ∃ b : Fin e ≃ Set.range (fun n : ℕ => f^[n] x),
      (∀ i, (b i).val = f^[i.val] x) ∧
      ∀ i, (b ⟨(i.val + 1) % e, Nat.mod_lt _ (Nat.pos_of_ne_zero fin)⟩).val =
        f (b i).val := by
  exact Q473.Volume.transverse_coset_cycle (rayThreeKernel ρ) v x
    (Nat.pos_of_ne_zero fin) (rayThreeKernel_index ρ v fin).2

end Q473Plus.Cad
