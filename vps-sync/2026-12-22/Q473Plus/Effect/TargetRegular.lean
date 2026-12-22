import Q473Plus.Effect.ErasedDirectThreshold
namespace Q473Plus.Effect.Payload
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {l a b : ℕ}
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (regular : ∀ m : ℕ, ∀ v ∈ chartSpace A h t (m,0), ∀ q,
      v / (H q).1^m ∈ Algebra.adjoin K ((fun z => z / (H q).1) ''
        (Submodule.span K (Set.range (fun j => (H j).1)) : Set S)))
include mem regular in
theorem targetRegular (s : S × (∀ j, A j))
    (T : J → S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (-1,a))
    (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1)) (i : Fin l) (j : J) (q : Fin l) :
    s.1 * ((H i).1 * (T j).1 ^ a) / (H q).1 ^ (b*a) ∈
      Algebra.adjoin K ((fun z => z / (H q).1) ''
        (Submodule.span K (Set.range (fun k => (H k).1)) : Set S)) := by
  apply regular
  rw [← tuple_generic]
  exact ⟨_,target_mem A h t s (H i) (T j) hs (mem i) (ht j),rfl⟩
end Q473Plus.Effect.Payload

