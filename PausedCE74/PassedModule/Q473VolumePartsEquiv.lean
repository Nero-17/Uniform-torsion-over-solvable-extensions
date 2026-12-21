import Q473VolumeBranchLocal
open Module
namespace Q473Plus.Cad
theorem volume_parts_equiv {I : Type} [Fintype I] {S : Type}
    [AddCommGroup S] [Module ℂ S] {F : I → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    (res : ∀ i, S →ₗ[ℂ] F i) (extend : ∀ i, F i →ₗ[ℂ] S)
    (sep : ∀ x, (∀ i, res i x = 0) → x = 0)
    (own : ∀ i x, res i (extend i x) = x)
    (other : ∀ i j, i ≠ j → ∀ x, res i (extend j x) = 0) :
    Nonempty (S ≃ₗ[ℂ] (∀ i, F i)) := by
  classical
  refine ⟨LinearEquiv.ofBijective (LinearMap.pi res) ⟨?_, ?_⟩⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply sep
    intro i
    rw [map_sub, sub_eq_zero]
    exact congrFun h i
  · intro y
    refine ⟨∑ i, extend i (y i), ?_⟩
    funext i
    change res i (∑ j, extend j (y j)) = y i
    rw [map_sum, Finset.sum_eq_single i]
    · exact own i _
    · intro j _ h
      exact other i j (Ne.symm h) _
    · simp
end Q473Plus.Cad
