import Q473StrataRecursionB
import SearchLift21Rational
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1200000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)







theorem recursionHitC (z : ∀ t, F t) (fields : ℕ → Coeff) (rep : ∀ t, Payload.Represents (fields t) (z t)) (hc : ∀ t, Function.Surjective (cs t))
    (P : Polynomial (MvPolynomial (Fin (bSize x)) (F a.1))) (hP : P.Monic)
    (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
    (inOpens : B ∈ (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).map
      (MvPolynomial.rename (fullEquiv J e x))) 
    (relation : ∀ v : Fin (bSize x + pSize J e x) → (AlgebraicClosure (F a.1)), Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ (fullEquiv J e x)) →
      (P.map (MvPolynomial.aeval (v ∘ fun i => (fullEquiv J e x) (.inl ((bEquiv x).symm i)))).toRingHom).eval
        (MvPolynomial.aeval v A / MvPolynomial.aeval v B) = 0) :
    let g := graphPoly21 (fullEquiv J e x) (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
    let dst := dst21 (targetEquiv21 J e x) g
    ∃ (b : Pair21 (bSize x + 1) (pSize J e x)) (k : ℕ),
      b.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
      b.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
      read21 J F cs f N e z fields rep ⟨x,a⟩ k =
        some (P.natDegree,⟨.inr (bSize x + 1,pSize J e x),a.1,b⟩) := by
  intro g dst
  have openB : ∀ v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1),
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) →
      MvPolynomial.aeval v B ≠ 0 := by
    intro v hv
    obtain ⟨b,hb,h⟩ := List.mem_map.mp inOpens
    rw [← h, MvPolynomial.aeval_rename]
    exact hv.2 b hb
  refine recursionHitB J F cs f N e z fields rep hc x a 0 P.natDegree (monic21 P) g
    (monic21_card P hP) ?_ ?_
  · intro v hv
    apply ratio21 (MvPolynomial.aeval v A) (MvPolynomial.aeval v B) (openB v hv)
    intro y
    exact (graphPoly21_spec (fullEquiv J e x) (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B v y).trans (and_iff_right hv)
  · intro v y hy
    obtain ⟨hv,he⟩ := (graphPoly21_spec (fullEquiv J e x) (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B v y).mp hy
    refine ⟨hv,?_⟩
    apply (monic21_spec P _ y).mpr
    rw [(eq_div_iff (openB v hv)).mpr he]
    exact relation v hv

#print axioms recursionHitC
end Q473Plus.Effect.FiniteProof.Lift19
