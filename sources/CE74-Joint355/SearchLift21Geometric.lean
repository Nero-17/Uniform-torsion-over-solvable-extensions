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
theorem geometricHit21 (hc : ∀ t, Function.Surjective (cs t))
    (x : WidthKey I D) (a : wideTables J x) (m d : ℕ)
    (dst : Polys21 (F a.1) (bSize x + (m+1)) (pSize J e x))
    (l : Polys21 (F a.1) (m+1) (bSize x))
    (g : Polys21 (F a.1) (m+1) (bSize x + pSize J e x))
    (degree : ∀ u : Fin (bSize x) → AlgebraicClosure (F a.1),
      Finite {y : Fin (m+1) → AlgebraicClosure (F a.1) // Raw21 l.1 l.2 (Sum.elim y u)} ∧
      Nat.card {y : Fin (m+1) → AlgebraicClosure (F a.1) // Raw21 l.1 l.2 (Sum.elim y u)} ≤ d)
    (graph : ∀ v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1),
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) →
      ∃! y : Fin (m+1) → AlgebraicClosure (F a.1), Raw21 g.1 g.2 (Sum.elim y v))
    (image : ∀ (v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1))
      (y : Fin (m+1) → AlgebraicClosure (F a.1)), Raw21 g.1 g.2 (Sum.elim y v) →
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) ∧
      Raw21 l.1 l.2 (Sum.elim y (v ∘ fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))) ∧
      Raw21 dst.1 dst.2 (Sum.elim y v ∘ targetIndex (fullEquiv J e x)
        (extraBase x (m+1)) (pEquiv J e x).symm)) :
    ∃ (b : Pair21 (bSize x + (m+1)) (pSize J e x)) (k : ℕ),
      b.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
      b.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
      read21 J F cs f N e z P rep ⟨x,a⟩ k =
        some (d,⟨.inr (bSize x + (m+1),pSize J e x),a.1,b⟩) := by
  have cover := layerSurj F cs f N hc a.1
  obtain ⟨b,hb,hb'⟩ := encode21 _ cover dst
  obtain ⟨t,ht,ht'⟩ := encode21 _ cover l
  obtain ⟨u,hu,hu'⟩ := encode21 _ cover g
  let code : Code21 (bSize x) (pSize J e x) := ⟨m,d,b,t,u⟩
  refine ⟨b,Encodable.encode code,hb,hb',read21_complete J F cs f N e z P rep x a code ?_⟩
  unfold tests21
  dsimp only [code]
  apply four21
  · simp only [rows21_spec,Function.comp_id,ht,ht']
    exact degree
  · simp only [rows21_spec,Function.comp_id,hu,hu']
    exact graph
  · simp only [rows21_spec,Function.comp_id,hu,hu',ht,ht',hb,hb']
    exact image

#print axioms geometricHit21
end Q473Plus.Effect.FiniteProof.Lift19
