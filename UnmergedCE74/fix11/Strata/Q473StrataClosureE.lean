import Q473StrataLiftB
import SearchLift21Complete
namespace Q473Plus.Effect.FiniteProof.Lift19
open IntermediateField Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)
    {R S L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field L]
    [Algebra R L] [Algebra S L] [IsFractionRing S L]

theorem primitiveReadWithDegree21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (ξ t)) {K : Type} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [IsScalarTower R K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (base : MvPolynomial (Fin (bSize x)) (F a.1) →+* R) (hb : Function.Surjective base)
    (q : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) →+* S)
    (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p :
      {p // p ∈ a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))} =>
        MvPolynomial.rename (fullEquiv J e x) p.val))
    (square : (algebraMap S L).comp (q.comp (MvPolynomial.rename
      (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom) =
        (algebraMap R L).comp base)
    : ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧
    (minpoly K z).natDegree = Module.finrank K (algebraicClosure K L) ∧
    Polynomial.aeval z.val (minpoly K z) = 0 ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      q B ≠ 0 ∧ z.val * algebraMap S L (q B) = algebraMap S L (q A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        ∃ j d : ℕ,
          read21 J F cs f N e ξ P rep ⟨x,v⟩ j =
            some (d,⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩) ∧
          Branches19Tables (wideOccurs J F cs f N) ⟨x,v⟩ d
            ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ := by
  obtain ⟨z,gen,rest⟩ := primitiveRead21 J F cs f N e x a ξ P rep (K := K) (L := L)
    hc base hb q hq ker square
  refine ⟨z,gen,?_,?_,rest⟩
  · have hz := Algebra.IsIntegral.isIntegral (R := K) z
    rw [← IntermediateField.adjoin.finrank hz, gen]
    exact (IntermediateField.topEquiv : (⊤ : IntermediateField K (algebraicClosure K L)) ≃ₐ[K] algebraicClosure K L).toLinearEquiv.finrank_eq
  · have h := congrArg (algebraicClosure K L).val (minpoly.aeval K z)
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
    exact h

#print axioms primitiveReadWithDegree21
end Q473Plus.Effect.FiniteProof.Lift19

