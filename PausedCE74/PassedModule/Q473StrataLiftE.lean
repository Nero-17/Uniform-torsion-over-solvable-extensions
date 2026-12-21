import Q473StrataLiftC
namespace Q473Plus.Effect.FiniteProof.Lift19
open IntermediateField Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)
noncomputable def baseCoordinates21 :
    MvPolynomial (Fin (bSize x)) (F a.1) →+* (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) :=
  (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a)).comp (MvPolynomial.rename
    (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom

variable {L : Type} [Ideal.IsPrime (equationIdeal21 J F cs f N e x a)] [Field L]
    [Algebra (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [IsFractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L]
theorem rangeRead21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (ξ t)) {K : Type} [Field K] [CharZero K] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) K] [IsFractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)) K]
    [Algebra K L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    : ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ≠ 0 ∧ z.val * algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) = algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) A) ∧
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
  refine quotientRead21 J F cs f N e x a ξ P rep (K := K) (L := L)
    hc (RingHom.rangeRestrict (baseCoordinates21 J F cs f N e x a)) ?_ ?_
  · rintro ⟨y,p,hp⟩
    exact ⟨p, Subtype.ext hp⟩
  · apply RingHom.ext
    intro p
    change algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L ((baseCoordinates21 J F cs f N e x a) p) = algebraMap (RingHom.range (baseCoordinates21 J F cs f N e x a)) L ((RingHom.rangeRestrict (baseCoordinates21 J F cs f N e x a)) p)
    rw [IsScalarTower.algebraMap_apply (RingHom.range (baseCoordinates21 J F cs f N e x a)) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L ((RingHom.rangeRestrict (baseCoordinates21 J F cs f N e x a)) p)]
    rfl

#print axioms rangeRead21
end Q473Plus.Effect.FiniteProof.Lift19

