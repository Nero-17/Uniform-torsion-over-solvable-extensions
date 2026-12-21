import Q473VolumeOrbitSum

namespace Q473Plus.Cad

theorem rayThreeKernel_all_sheets {ι W : Type} [Fintype ι] [AddCommGroup W]
    (ρ : Multiplicative W →* ((ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)))
    (v : W) (fin : orderOf (ρ (Multiplicative.ofAdd v)) ≠ 0) :
    let e := orderOf (ρ (Multiplicative.ofAdd v))
    ∃ (I : Type) (b : I × Fin e ≃ (W ⧸ rayThreeKernel ρ)),
      IsLeast {n : ℕ | 0 < n ∧ n • v ∈ rayThreeKernel ρ} e ∧
      ∀ k (i : Fin e), b (k, ⟨(i.val + 1) % e, Nat.mod_lt _ (Nat.pos_of_ne_zero fin)⟩) =
        b (k,i) + QuotientAddGroup.mk v := by
  obtain ⟨least, period⟩ := rayThreeKernel_index ρ v fin
  obtain ⟨I, b, step⟩ := Q473.Volume.transverse_all_sheets
    (rayThreeKernel ρ) v (Nat.pos_of_ne_zero fin) period
  exact ⟨I, b, least, step⟩

end Q473Plus.Cad
