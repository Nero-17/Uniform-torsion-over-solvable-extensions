import Q473Plus.Effect.ProjectivePivots
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K J : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] [Fintype J] [Nonempty J]

theorem projective_overlap (idx : J → live g)
    (s : ∀ i, Γ(X,projectiveOpen g (idx i)))
    (hs : ∀ i, Nonempty (X.basicOpen (s i))) (D : X.Modules)
    (triv : ∀ i, SheafOfModules.over D (X.basicOpen (s i)) ≅ SheafOfModules.unit _) :
    letI := baseField π
    let U := fun i => X.basicOpen (s i)
    letI : ∀ i, Nonempty (U i) := hs
    let A := fun i => imageRing π (U i)
    let h := fun i => pivots g (idx i)
    let p := genericPoint X
    ∃ (hp : ∀ i, p ∈ U i) (t f : J → X.functionFieldˣ) (δ : J → ℕ)
      (ratios : ∀ i q, (f i : X.functionField) * (h q : X.functionField) ^ δ i ∈ A q),
      (∀ i, IsUnit (⟨_,ratios i i⟩ : A i)) ∧
      (∀ i q, (t i : X.functionField) / (t q : X.functionField) ∈
        Algebra.adjoin K (insert (((f i : X.functionField) * (h q : X.functionField) ^ δ i)⁻¹)
          (A q : Set X.functionField))) ∧
      ∀ i k, chartFactor h t (0,1) i • D.presheaf.germ _ p (hp i)
        (frameOfIso D (U i) (triv i)) =
      chartFactor h t (0,1) k • D.presheaf.germ _ p (hp k)
        (frameOfIso D (U k) (triv k)) := by
  letI := baseField π
  let U := fun i => X.basicOpen (s i)
  letI : ∀ i, Nonempty (U i) := hs
  let A := fun i => imageRing π (U i)
  have aff (i) : IsAffineOpen (U i) := (projective_affine g π (idx i)).basicOpen (s i)
  let j := atlasMap π U aff
  let h := fun i => pivots g (idx i)
  have eq : tupleOpen A j = U := funext (atlas_range π U aff)
  have aux (W : J → X.Opens) (hw : tupleOpen A j = W)
      (u : ∀ i, SheafOfModules.over D (W i) ≅ SheafOfModules.unit _) :
      ∃ (v : ∀ i, SheafOfModules.over D (tupleOpen A j i) ≅ SheafOfModules.unit _),
      ∀ t : J → X.functionFieldˣ,
        (∀ i k, chartFactor h t (0,1) i • D.presheaf.germ _ (genericPoint X) (atlas_generic π U aff i)
          (frameOfIso D _ (v i)) =
        chartFactor h t (0,1) k • D.presheaf.germ _ (genericPoint X) (atlas_generic π U aff k)
          (frameOfIso D _ (v k))) →
        ∃ hp : ∀ i, genericPoint X ∈ W i, ∀ i k,
          chartFactor h t (0,1) i • D.presheaf.germ _ (genericPoint X) (hp i)
            (frameOfIso D _ (u i)) =
          chartFactor h t (0,1) k • D.presheaf.germ _ (genericPoint X) (hp k)
            (frameOfIso D _ (u k)) := by
    subst W
    exact ⟨u,fun _ q => ⟨atlas_generic π U aff,q⟩⟩
  obtain ⟨v,hv⟩ := aux U eq triv
  obtain ⟨t,f,d,r,unit,hover,norm⟩ := atlas_overlap A h j
    (fun i => projectiveOpen g (idx i)) (fun i => projective_affine g π (idx i))
    (genericPoint X) (fun i => live_point g (idx i)) (atlas_generic π U aff)
    (RingEquiv.refl X.functionField) (atlas_value π U aff)
    (fun i q => projectiveRatio g (idx i) (idx q))
    (fun i q => projective_cut g (idx i) (idx q))
    (fun i q => projective_ratios g (idx i) (idx q)) s (atlas_range π U aff) D v
  obtain ⟨hp,hp'⟩ := hv t norm
  exact ⟨hp,t,f,d,r,unit,hover,hp'⟩
end
end Q473Plus.Effect.Payload
