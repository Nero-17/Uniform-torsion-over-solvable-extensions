import AtlasStrat22Base
import Q473StrataInterfacesF
import Q473StrataLiftE
import Q473StrataInterfacesE
set_option synthInstance.maxSize 5000
namespace Q473Plus.Effect.FiniteProof.Lift19
open Q473Plus.Effect.AtlasStrat22 IntermediateField Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)
variable {Ω : Type} [Field Ω] [Algebra (F a.1) Ω]
variable {L : Type}  [Field L]
    [Algebra (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [IsFractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L]
theorem denseSourceClosedDrop21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (ξ t)) {K : Type} [Field K] [CharZero K] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) K] [IsFractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)) K]
    [Algebra K L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (w : Fin (bSize x + pSize J e x) → Ω) (hw : (fun w : Fin (bSize x + pSize J e x) → Ω =>
  Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (w ∘ fullEquiv J e x)) w)
    (dense : ∀ p : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1), (∃ v, (fun w : Fin (bSize x + pSize J e x) → Ω =>
  Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (w ∘ fullEquiv J e x)) v ∧ MvPolynomial.aeval v p ≠ 0) → MvPolynomial.aeval w p ≠ 0)
    (reduced : ∀ p : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1), (∀ v, (fun w : Fin (bSize x + pSize J e x) → Ω =>
  Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (w ∘ fullEquiv J e x)) v → MvPolynomial.aeval v p = 0) → p ∈ (equationIdeal21 J F cs f N e x a))
    : ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ≠ 0 ∧ z.val * algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) = algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      ((equationIdeal21 J F cs f N e x a) < (equationIdeal21 J F cs f N e x a) ⊔ Ideal.span {B}) ∧
      (∃ d m : ℕ, ringKrullDim (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) = d ∧ baseRank (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) (d+1) ∧
        baseRank ((MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) ⧸ Ideal.span {Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B}) m ∧ m < d+1 ∧
        ∀ t, baseRank ((MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) ⧸ Ideal.span {Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B}) t → t < d+1) ∧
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
  have detect : ∀ p : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1),
      MvPolynomial.aeval w p = 0 → p ∈ (equationIdeal21 J F cs f N e x a) := by
    intro p hp
    apply reduced p
    intro v hv
    by_contra hn
    exact dense p ⟨v,hv,hn⟩ hp
  haveI : Ideal.IsPrime (equationIdeal21 J F cs f N e x a) := sourceIdealPrime21 J F cs f N e x a w hw detect
  obtain ⟨z,hz,A,B,b,nz,rest⟩ :=
    denseSourceRead21 J F cs f N e x a ξ P rep (K := K) (L := L) hc w hw dense reduced
  have strict : (equationIdeal21 J F cs f N e x a) < (equationIdeal21 J F cs f N e x a) ⊔ Ideal.span {B} := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have mem : B ∈ Ideal.span ({B} : Set (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))) :=
      Ideal.subset_span (Set.mem_singleton B)
    exact nz (Ideal.Quotient.eq_zero_iff_mem.mpr ((le_trans le_sup_right h) mem))
  obtain ⟨rel,decode,hit⟩ := rest
  exact ⟨z,hz,A,B,b,nz,rel,decode,strict,
    principal_base_rank (F a.1) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) nz,hit⟩

#print axioms denseSourceClosedDrop21
end Q473Plus.Effect.FiniteProof.Lift19