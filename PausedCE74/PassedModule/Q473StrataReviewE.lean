import Q473StrataReviewC
import Q473StrataReviewB
import SearchLift21Geometric
import SearchLift21Complete
import SearchLift21Four
import SearchLift21Tables
import SearchLift21Raw
import SearchExtend19Tower
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option synthInstance.maxSize 5000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (z t))

set_option maxHeartbeats 1000000 in
theorem geometricHit21SingleCoordinate (hc : ∀ t, Function.Surjective (cs t))
    (x : WidthKey I D) (a : wideTables J x) (d : ℕ)
    (dst : Polys21 (F a.1) (bSize x + 1) (pSize J e x))
    (l : Polys21 (F a.1) 1 (bSize x))
    (g : Polys21 (F a.1) 1 (bSize x + pSize J e x))
    (poly : (Fin (bSize x) → AlgebraicClosure (F a.1)) → Polynomial (AlgebraicClosure (F a.1)))
    (monic : ∀ u, (poly u).Monic)
    (deg : ∀ u, (poly u).natDegree ≤ d)
    (row : MvPolynomial (Fin 1 ⊕ Fin (bSize x)) (F a.1))
    (member : row ∈ l.1)
    (specialize : ∀ (u : Fin (bSize x) → AlgebraicClosure (F a.1))
      (y : Fin 1 → AlgebraicClosure (F a.1)),
      MvPolynomial.aeval (Sum.elim y u) row = (poly u).eval (y 0))
    (graph : ∀ v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1),
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) →
      ∃! y : Fin 1 → AlgebraicClosure (F a.1), Raw21 g.1 g.2 (Sum.elim y v))
    (image : ∀ (v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1))
      (y : Fin 1 → AlgebraicClosure (F a.1)), Raw21 g.1 g.2 (Sum.elim y v) →
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) ∧
      Raw21 l.1 l.2 (Sum.elim y (v ∘ fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))) ∧
      Raw21 dst.1 dst.2 (Sum.elim y v ∘ targetIndex (fullEquiv J e x)
        (extraBase x 1) (pEquiv J e x).symm)) :
    ∃ (b : Pair21 (bSize x + 1) (pSize J e x)) (k : ℕ),
      b.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
      b.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
      read21 J F cs f N e z P rep ⟨x,a⟩ k =
        some (d,⟨.inr (bSize x + 1,pSize J e x),a.1,b⟩) := by
  refine geometricHit21Row J F cs f N e z P rep hc x a 0 d dst l g poly monic deg
    row member specialize ?_ graph image
  intro u y y' _ _ he
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]
  exact he

#print axioms geometricHit21SingleCoordinate
end Q473Plus.Effect.FiniteProof.Lift19

