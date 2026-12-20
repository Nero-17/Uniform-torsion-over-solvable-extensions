import AtlasSectionActual
import AtlasSectionGlueSingle
namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {L T Ω : Type} [Field L] [Field T] [Field Ω] [Algebra L Ω]
  [Algebra L T] [IsAlgClosed T] {X : Scheme.{0}} [IsIntegral X]
set_option maxHeartbeats 3500000
theorem ratio_of_section_queries
    (π : X ⟶ Spec (CommRingCat.of L)) (dim : ℕ)
    [IsProper π] {J I : Type} [Fintype I] (U : J → X.Opens) [∀ j, Nonempty (U j)]
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (idx : J → live g) (t : J → X.functionFieldˣ) (i : J) {l : ℕ}
    (d : Fin l ≃ live g) (D : X.Modules) (can : fixedCanonical π D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k)))
    (refs : SchemeCitations) (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (e : ℕ) (he : 0 < e) {n : ℕ} (overlap : J → Query L (Fin n))
    (left right fi fj : J → Fin n)
    (passed : ∀ j, Query.holds id (sectionGlueSingle (overlap j) (left j)
      (right j) (fi j) (fj j)) (Fin.elim0 : Fin 0 → T))
    (w : letI := baseField π
         let A := fun k => imageRing π (U k)
         let h := fun k => pivots g (idx k)
         (∀ q j, (pivots g (d q) : X.functionField)⁻¹ * chartFactor h t (1,0) j ∈ A j) ∧
         ∃ (a : ∀ j, A j) (v : A i →ₐ[L] Ω) (ι : X.functionField →ₐ[L] T), v (a i) ≠ 0 ∧
           ∀ j, ∃ x : Fin n → T, Query.holds id (overlap j) x ∧
             x (left j) = ι (a j : X.functionField) ∧ x (right j) = ι (a i : X.functionField) ∧
             x (fi j) = ι (chartFactor h t (-1,e) i) ∧ x (fj j) = ι (chartFactor h t (-1,e) j)) :
    ∃ M, fixedCanonical π M ∧ ratioDimension π M = dim := by
  letI := baseField π
  obtain ⟨reg,a,v,ι,hv,hg⟩ := w
  have hm := sectionGlueQuery (fun k => imageRing π (U k)) (fun k => pivots g (idx k))
    t (-1,e) ι i a overlap left right fi fj
    (fun j => (sectionGlueSingle_spec _ _ _ _ _ _).mp (passed j)) hg
  exact (negative_of_local_evaluation (Ω := Ω) π dim U g idx t i d D can f cover hp norm
    ι.toRingHom e he ⟨reg,a,v,hv,hm⟩).ratio refs dimension hd
#print axioms ratio_of_section_queries
end Q473Plus.Effect.Payload
