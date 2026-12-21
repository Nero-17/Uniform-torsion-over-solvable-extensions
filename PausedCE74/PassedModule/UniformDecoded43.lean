import ChildBase43
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory MvPolynomial Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K B T : Type} [Field K]

theorem uniformDecoded43 (es gs : List (MvPolynomial (B ⊕ T) K))
    (b : MvPolynomial (B ⊕ T) K) :
    let G := chartFamily es gs.prod
    let D := (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (chartIdeal es gs.prod)
          (rename some b))).carrier
    ∀ [IsIntegral G.B] [NoetherianSpace ↥G.B] [NoetherianSpace ↥G.X]
      (W : G.B.Opens), genericPoint G.B ∈ W →
    complementDimension38 G D (genericPoint G.B) < (size G).1.pred →
    (∀ Z : Set ↥G.B, IsClosed Z → IsIrreducible Z →
      ∃ U : Set ↥G.B, IsOpen U ∧ (Z ∩ U).Nonempty ∧
        ∀ x ∈ U ∩ Z, ∀ y ∈ U ∩ Z, complementDimension38 G D x = complementDimension38 G D y) →
    ∃ V : G.B.Opens, genericPoint G.B ∈ V ∧ V ≤ W ∧
      ∀ s : MvPolynomial B K,
        (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V.carrier →
        decodedHit37 es gs b (rename Sum.inl s) := by
  intro G D int nb nx W hw drop seed
  obtain ⟨V,hv,sub,hits⟩ := uniformHitNative38 G D W hw drop seed
  refine ⟨V,hv,sub,?_⟩
  intro s inside
  let C := chartFamily (b :: es) (rename Sum.inl s * gs.prod)
  exact hits C C.π (fun y => inside (childBase43 es b gs.prod s y))

#print axioms uniformDecoded43
end Q473Plus.Effect.FiniteProof.Strat23Support
