import Q473StrataRecursionC
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1200000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)







theorem recursionHitD [∀ i, DecidableEq (J i)] (z : ∀ t, F t) (fields : ℕ → Coeff) (rep : ∀ t, Payload.Represents (fields t) (z t)) (hc : ∀ t, Function.Surjective (cs t))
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
        some (P.natDegree,⟨.inr (bSize x + 1,pSize J e x),a.1,b⟩) ∧
      Branches19Tables (wideOccurs J F cs f N) ⟨x,a⟩ P.natDegree
        ⟨.inr (bSize x + 1,pSize J e x),a.1,b⟩ := by
  intro g dst
  obtain ⟨b,k,he,ho,read⟩ := recursionHitC J F cs f N e x a z fields rep hc P hP A B inOpens relation
  exact ⟨b,k,he,ho,read,read21_sound J F cs f N e z fields rep ⟨x,a⟩ k P.natDegree _ read⟩

#print axioms recursionHitD
end Q473Plus.Effect.FiniteProof.Lift19
