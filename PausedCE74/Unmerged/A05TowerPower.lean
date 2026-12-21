import Q473TateTowerReduction

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd Q473Plus.Cad.LevelThree

theorem towerThreeFromPower (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] {u : ℕ} (hu : 0 < u)
    (surj : ∀ t : M, ∃ x : M, (3:ℕ)^u • x = t) :
    Function.Bijective (tripleReduction (reduceTowerThree R M)
      (reduceTowerThree_kernel R M)) := by
  apply reduceTowerThree_bijective R M
  intro t
  obtain ⟨x,hx⟩ := surj t
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  refine ⟨(3:ℕ)^n • x, ?_⟩
  rw [hn, pow_succ', mul_smul] at hx
  exact hx

end Q473Plus.Cad.Fiber7
