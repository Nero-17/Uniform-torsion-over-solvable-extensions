import Q473Plus.Effect.ProjectiveExactSystem
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem overlap_generators {n : ℕ} (e : Fin n ≃ live g) (i : live g)
    (s : Γ(X,projectiveOpen g i)) [Nonempty (X.basicOpen s)] :
    let _ := baseField π
    let _ : Nonempty (projectiveOpen g i) := i.property
    Algebra.adjoin K (Set.range (Fin.cons (X.germToFunctionField _ s)⁻¹
      (fun k => X.germToFunctionField _ (projectiveRatio g (e k) i)) :
      Fin (n+1) → X.functionField)) = imageRing π (X.basicOpen s) := by
  let _ := baseField π
  let _ : Nonempty (projectiveOpen g i) := i.property
  let _ := (baseRing π (projectiveOpen g i)).toAlgebra
  let r := fun j => X.germToFunctionField _ (projectiveRatio g j i)
  have eq : Algebra.adjoin K (Set.range (r ∘ e)) = imageRing π (projectiveOpen g i) := by
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    have h := congrArg (Subalgebra.map (chartEmbedding π (projectiveOpen g i)))
      (projective_generates π g i)
    rw [AlgHom.map_adjoin,Algebra.map_top,← Set.range_comp] at h
    exact h
  rw [image_basic_eq π _ (projective_affine g π i) s]
  let z := (X.germToFunctionField _ s)⁻¹
  change Algebra.adjoin K (Set.range (Fin.cons z (r ∘ e) : Fin (n+1) → X.functionField)) =
    Algebra.adjoin K (insert z (imageRing π (projectiveOpen g i) : Set X.functionField))
  rw [← eq]
  have hr : Set.range (Fin.cons z (r ∘ e) : Fin (n+1) → X.functionField) =
      insert z (Set.range (r ∘ e)) := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      cases k using Fin.cases with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k,rfl⟩
    · rintro (rfl | ⟨k,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨k.succ,rfl⟩
  rw [hr]
  apply le_antisymm (Algebra.adjoin_mono (Set.insert_subset_insert Algebra.subset_adjoin))
  apply Algebra.adjoin_le
  exact Set.insert_subset (Algebra.subset_adjoin (Set.mem_insert z _))
    (Algebra.adjoin_mono (Set.subset_insert z _))
end
end Q473Plus.Effect.Payload

