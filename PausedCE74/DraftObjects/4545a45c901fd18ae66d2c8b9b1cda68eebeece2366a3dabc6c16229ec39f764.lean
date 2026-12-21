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
local notation "𝓘" => equationIdeal21 J F cs f N e x a
local notation "𝓢" => (MvPolynomial (Fin (bSize x + pSize J e x)) (F (Prod.fst a)) ⧸ 𝓘)
noncomputable def baseCoordinates21 :
    MvPolynomial (Fin (bSize x)) (F a.1) →+* 𝓢 :=
  (Ideal.Quotient.mk 𝓘).comp (MvPolynomial.rename
    (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom

local notation "φₑ" => baseCoordinates21 J F cs f N e x a
local notation "𝓡" => RingHom.range φₑ
variable {L : Type} [Ideal.IsPrime 𝓘] [Field L]
    [Algebra 𝓢 L] [IsFractionRing 𝓢 L] [Algebra 𝓡 L] [IsScalarTower 𝓡 𝓢 L]
theorem rangeRead21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (ξ t)) {K : Type} [Field K] [CharZero K] [Algebra 𝓡 K] [IsFractionRing 𝓡 K]
    [Algebra K L] [IsScalarTower 𝓡 K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    : ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk 𝓘 B ≠ 0 ∧ z.val * algebraMap 𝓢 L (Ideal.Quotient.mk 𝓘 B) = algebraMap 𝓢 L (Ideal.Quotient.mk 𝓘 A) ∧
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
    hc (RingHom.rangeRestrict φₑ) ?_ ?_
  · rintro ⟨y,p,hp⟩
    exact ⟨p, Subtype.ext hp⟩
  · apply RingHom.ext
    intro p
    change algebraMap 𝓢 L (φₑ p) = algebraMap 𝓡 L ((RingHom.rangeRestrict φₑ) p)
    rw [IsScalarTower.algebraMap_apply 𝓡 𝓢 L ((RingHom.rangeRestrict φₑ) p)]
    rfl

#print axioms rangeRead21
end Q473Plus.Effect.FiniteProof.Lift19

