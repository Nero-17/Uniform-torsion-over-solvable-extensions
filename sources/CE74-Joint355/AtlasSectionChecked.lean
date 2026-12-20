import AtlasSectionRatio
import AtlasSectionProjective
import AtlasSectionFrameSpan
import AtlasSectionGlueTransfer
import AtlasSectionPointEval
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K L T Ω : Type} [Field K] [Field L] [Field T] [Field Ω] [Algebra L Ω]
  [Algebra K L] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
  [Algebra L T] [IsAlgClosed T] {X : Scheme.{0}} [IsIntegral X]
set_option maxHeartbeats 4000000
theorem ratio_of_checked_local_sections
    (π : X ⟶ Spec (CommRingCat.of L)) (dim : ℕ)
    [IsProper π] {J I : Type} [Fintype I] (U : J → X.Opens) [∀ j, Nonempty (U j)]
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (idx : J → live g) (sub : ∀ j, U j ≤ projectiveOpen g (idx j)) (i : J) {l : ℕ}
    (d : Fin l ≃ live g) (D : X.Modules) (can : fixedCanonical π D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (refs : SchemeCitations) (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (e : ℕ) (he : 0 < e) {n : ℕ} (overlap : J → Query L (Fin n))
    (left right fi fj : J → Fin n)
    (passed : ∀ j, Query.holds id (sectionGlueSingle (overlap j) (left j)
      (right j) (fi j) (fj j)) (Fin.elim0 : Fin 0 → Ω))
    {m c : ℕ} (z : Fin c → L)
    (E : List (Formula K (Fin m ⊕ Fin c))) (w : Formula K (Fin m ⊕ Fin c))
    (hit : Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z))
    (data : letI := baseField π
            let A := fun k => imageRing π (U k)
            let h := fun k => pivots g (idx k)
            ∀ t : J → X.functionFieldˣ,
              (∀ j k, chartFactor h t (0,1) j • D.presheaf.germ _ _ (hp j)
                (frameOfIso D (U j) (f j)) = chartFactor h t (0,1) k •
                D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k))) →
              ∃ (a : ∀ j, A j) (x : Fin m → A i) (ι : X.functionField →ₐ[L] T),
                Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x (E.map (specializeGraphParameter z)) ∧
                a i = chartExpression x (specializeGraphParameter z w) ∧
                ∀ j, ∃ y : Fin n → T, Query.holds id (overlap j) y ∧
                  y (left j) = ι (a j : X.functionField) ∧ y (right j) = ι (a i : X.functionField) ∧
                  y (fi j) = ι (chartFactor h t (-1,e) i) ∧ y (fj j) = ι (chartFactor h t (-1,e) j)) :
    ∃ M, fixedCanonical π M ∧ ratioDimension π M = dim := by
  letI := baseField π
  obtain ⟨t,norm⟩ := atlas_frame_normalize_of_iso U D f hp i (fun j => pivots g (idx j))
  obtain ⟨a,x,ι,full,rel,eq,hg⟩ := data t norm
  obtain ⟨v,hv⟩ := sectionPointEval z E w x full rel hit
  exact ratio_of_section_queries (T := T) (Ω := Ω) π dim U g idx t i d D can f cover hp norm
    refs dimension hd e he overlap left right fi fj
    (fun j => (closedQueryTransfer _ _ (Fin.elim0 : Fin 0 → T)).mp (passed j))
    ⟨projective_tuple_regular π U g idx sub t d,a,v,ι,by rw [eq]; exact hv,hg⟩
#print axioms ratio_of_checked_local_sections
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
