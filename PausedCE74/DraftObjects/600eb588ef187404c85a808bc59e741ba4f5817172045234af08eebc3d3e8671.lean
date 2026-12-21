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
theorem geometricHit21Monic (hc : ∀ t, Function.Surjective (cs t))
    (x : WidthKey I D) (a : wideTables J x) (m d : ℕ)
    (dst : Polys21 (F a.1) (bSize x + (m+1)) (pSize J e x))
    (l : Polys21 (F a.1) (m+1) (bSize x))
    (g : Polys21 (F a.1) (m+1) (bSize x + pSize J e x))
    (poly : (Fin (bSize x) → AlgebraicClosure (F a.1)) → Polynomial (AlgebraicClosure (F a.1)))
    (monic : ∀ u, (poly u).Monic)
    (deg : ∀ u, (poly u).natDegree ≤ d)
    (root : ∀ (u : Fin (bSize x) → AlgebraicClosure (F a.1)) (y : Fin (m+1) → AlgebraicClosure (F a.1)), Raw21 l.1 l.2 (Sum.elim y u) → (poly u).IsRoot (y 0))
    (unique : ∀ (u : Fin (bSize x) → AlgebraicClosure (F a.1)) (y y' : Fin (m+1) → AlgebraicClosure (F a.1)), Raw21 l.1 l.2 (Sum.elim y u) →
      Raw21 l.1 l.2 (Sum.elim y' u) → y 0 = y' 0 → y = y')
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
  classical
  refine geometricHit21 J F cs f N e z P rep hc x a m d dst l g ?_ graph image
  intro u
  let R := (poly u).roots.toFinset
  let mapRoot : {y : Fin (m+1) → AlgebraicClosure (F a.1) // Raw21 l.1 l.2 (Sum.elim y u)} → ↥R :=
    fun y => ⟨y.val 0, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (monic u).ne_zero).mpr (root u y.val y.property))⟩
  have inj : Function.Injective mapRoot := by
    intro y y' h
    exact Subtype.ext (unique u y.val y'.val y.property y'.property (congrArg Subtype.val h))
  refine ⟨Finite.of_injective mapRoot inj, ?_⟩
  calc
    _ ≤ Nat.card ↥R := Nat.card_le_card_of_injective mapRoot inj
    _ = R.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (poly u).roots.card := Multiset.toFinset_card_le _
    _ ≤ (poly u).natDegree := Polynomial.card_roots' _
    _ ≤ d := deg u

#print axioms geometricHit21Monic
end Q473Plus.Effect.FiniteProof.Lift19

