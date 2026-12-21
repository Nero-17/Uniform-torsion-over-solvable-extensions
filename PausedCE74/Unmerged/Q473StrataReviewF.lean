import Q473StrataReviewE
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
theorem geometricHit21MonicTable (hc : ∀ t, Function.Surjective (cs t))
    (x : WidthKey I D) (a : wideTables J x) (d : ℕ)
    (dst : Polys21 (F a.1) (bSize x + 1) (pSize J e x))
    (l : Polys21 (F a.1) 1 (bSize x))
    (g : Polys21 (F a.1) 1 (bSize x + pSize J e x))
    (Q : Polynomial (MvPolynomial (Fin (bSize x)) (F a.1)))
    (hQ : Q.Monic) (bound : Q.natDegree ≤ d)
    (member : Q.eval₂ (MvPolynomial.rename Sum.inr).toRingHom
      (MvPolynomial.X (.inl 0)) ∈ l.1)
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
  refine geometricHit21SingleCoordinate J F cs f N e z P rep hc x a d dst l g
    (fun u => Q.map (MvPolynomial.aeval u).toRingHom)
    (fun u => hQ.map _) (fun _ => Polynomial.natDegree_map_le.trans bound)
    _ member ?_ graph image
  intro u y
  clear member bound hQ
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, Polynomial.map_add,
      Polynomial.eval_add, hp, hq]
  | monomial n c =>
    have h : (Sum.elim y u) ∘ Sum.inr = u := rfl
    simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial, MvPolynomial.aeval_rename, h]

#print axioms geometricHit21MonicTable
end Q473Plus.Effect.FiniteProof.Lift19
