import Q473Plus.Effect.ImageBasicEq
namespace Q473Plus.Effect.Payload
variable {K S : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}

theorem explicit_chart (A B : Subalgebra K S) (x : Fin l → S) (b : S)
    (hB : B = Algebra.adjoin K (Set.range x))
    (hA : A = Algebra.adjoin K (insert b (B : Set S))) :
    ∃ y : Fin (l+1) → A, (∀ i, (y i : S) = Fin.cons (α := fun _ => S) b x i) ∧
      Algebra.adjoin K (Set.range y) = ⊤ := by
  let z : Fin (l+1) → S := Fin.cons (α := fun _ => S) b x
  have h : Algebra.adjoin K (Set.range z) = A := by
    rw [hA]
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · have hx : x j ∈ B := by rw [hB];exact Algebra.subset_adjoin (Set.mem_range_self _)
        simpa [z] using (Algebra.subset_adjoin (R := K) (Set.mem_insert_of_mem b hx))
    · apply Algebra.adjoin_le
      refine Set.insert_subset (Algebra.subset_adjoin ⟨0,rfl⟩) ?_
      rw [hB]
      exact Algebra.adjoin_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.succ,by simp [z]⟩)
  let y : Fin (l+1) → A := fun i => ⟨z i,by rw [← h];exact Algebra.subset_adjoin (Set.mem_range_self _)⟩
  refine ⟨y,fun _ => rfl,top_unique ?_⟩
  have eq : (Algebra.adjoin K (Set.range y)).map A.val = A := by
    rw [AlgHom.map_adjoin,← Set.range_comp]
    exact h
  intro a _
  have mem : (a : S) ∈ (Algebra.adjoin K (Set.range y)).map A.val := by rw [eq];exact a.property
  obtain ⟨v,hv,ev⟩ := mem
  exact (show v = a from Subtype.ext ev) ▸ hv
end Q473Plus.Effect.Payload
