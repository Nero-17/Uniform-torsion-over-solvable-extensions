import Q473Plus.Effect.FixedTuple
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J]
  (A : J → Subalgebra K S) (h t : J → Sˣ) {l b : ℕ}
  (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))

theorem ordered_tuples (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (ht : ∀ i, T i ∈ tupleSpace A h t (b,-1))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (units : ∀ j, IsUnit ((T j).2 j)) (c : ℕ) :
    let P := positiveSystem A H (b+c) ∘ order (Fin (b+c) → Fin l)
    let Q := negativeSystem A H T c ∘ order (J × Fin l)
    (∀ k, P k ∈ tupleSpace A h t (((b+c : ℕ) : ℤ),0)) ∧
    (∀ k, Q k ∈ tupleSpace A h t (((b+c : ℕ) : ℤ),-1)) ∧
    (∀ i, ∃ k, IsUnit ((P k).2 i)) ∧ (∀ i, ∃ k, IsUnit ((Q k).2 i)) ∧
    (∀ i k, (P k).2 i = posCoords A H i b c k) ∧
    (∀ i k, (Q k).2 i = negCoords A H T i c k) := by
  refine ⟨fun _ => positive_mem A h t H hh _ _,fun _ => negative_mem A h t H T hh ht _ _,
    ?_,?_,?_,?_⟩
  · intro i
    obtain ⟨w,hw⟩ := (local_generators A h t H T hh pivot units (b+c) c i).1
    exact ⟨(order _).symm w, by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hw⟩
  · intro i
    obtain ⟨w,hw⟩ := (local_generators A h t H T hh pivot units (b+c) c i).2
    exact ⟨(order _).symm w, by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hw⟩
  · intro i k
    simp [positiveSystem,posCoords,Prod.snd_prod,Finset.prod_apply]
  · intro i k
    simp [negativeSystem,negCoords]
end
end Q473Plus.Effect.Payload
