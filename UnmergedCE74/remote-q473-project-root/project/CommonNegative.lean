import CommonSection
import CommonDominantFamily
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
set_option maxHeartbeats 3500000
inductive NegativeSectionProof (π : X ⟶ Spec (CommRingCat.of L)) (dim : ℕ) : Prop where
  | tuple [IsProper π] {J I : Type} [Fintype I] (U : J → X.Opens) [∀ j, Nonempty (U j)]
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (idx : J → live g) (t : J → X.functionFieldˣ) (i : J) {l : ℕ}
    (d : Fin l ≃ live g) (D : X.Modules) (can : fixedCanonical π D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k)))
    (w : letI := baseField π
         let A := fun k => imageRing π (U k)
         let h := fun k => pivots g (idx k)
         ∃ H : Fin l → X.functionField × (∀ k, A k),
           (∀ q, H q ∈ tupleSpace A h t (1,0)) ∧
           (∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) ∧
           ∃ e : ℕ, 0 < e ∧ ∃ s ∈ tupleSpace A h t (-1,e), s ≠ 0) :
      NegativeSectionProof π dim

theorem NegativeSectionProof.ratio {π : X ⟶ Spec (CommRingCat.of L)} {dim : ℕ}
    (w : NegativeSectionProof π dim) (refs : SchemeCitations)
    (dimension : topologicalKrullDim X = dim) (hd : 0 < dim) :
    ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim := by
  cases w with
  | tuple U g idx t i d D can f cover hp norm ws =>
    letI := baseField π
    obtain ⟨H,hm,he,e,hpos,s,hs,hn⟩ := ws
    exact ⟨D,can,ratio_of_negative_tuple π U g idx t i d D f refs cover hp norm
      dimension hd H hm he e hpos s hs hn⟩
#print axioms NegativeSectionProof.ratio
end Q473Plus.Effect.Payload
