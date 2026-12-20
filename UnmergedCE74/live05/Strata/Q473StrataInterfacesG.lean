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
local notation "𝓘" => equationIdeal21 J F cs f N e x a
local notation "𝓢" => (MvPolynomial (Fin (bSize x + pSize J e x)) (F (Prod.fst a)) ⧸ 𝓘)
variable {Ω : Type} [Field Ω] [Algebra (F a.1) Ω]
local notation "src21" => (fun w : Fin (bSize x + pSize J e x) → Ω =>
  Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (w ∘ fullEquiv J e x))
local notation "φₑ" => baseCoordinates21 J F cs f N e x a
local notation "𝓡" => RingHom.range φₑ
variable {L : Type}  [Field L]
    [Algebra 𝓢 L] [IsFractionRing 𝓢 L] [Algebra 𝓡 L] [IsScalarTower 𝓡 𝓢 L]
theorem denseSourceClosedDrop21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (ξ t)) {K : Type} [Field K] [CharZero K] [Algebra 𝓡 K] [IsFractionRing 𝓡 K]
    [Algebra K L] [IsScalarTower 𝓡 K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (w : Fin (bSize x + pSize J e x) → Ω) (hw : src21 w)
    (dense : ∀ p : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1), (∃ v, src21 v ∧ MvPolynomial.aeval v p ≠ 0) → MvPolynomial.aeval w p ≠ 0)
    (reduced : ∀ p : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1), (∀ v, src21 v → MvPolynomial.aeval v p = 0) → p ∈ 𝓘)
    : ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk 𝓘 B ≠ 0 ∧ z.val * algebraMap 𝓢 L (Ideal.Quotient.mk 𝓘 B) = algebraMap 𝓢 L (Ideal.Quotient.mk 𝓘 A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      (𝓘 < 𝓘 ⊔ Ideal.span {B}) ∧
      (∃ d m : ℕ, ringKrullDim 𝓢 = d ∧ baseRank 𝓢 (d+1) ∧
        baseRank (𝓢 ⧸ Ideal.span {Ideal.Quotient.mk 𝓘 B}) m ∧ m < d+1 ∧
        ∀ t, baseRank (𝓢 ⧸ Ideal.span {Ideal.Quotient.mk 𝓘 B}) t → t < d+1) ∧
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
      MvPolynomial.aeval w p = 0 → p ∈ 𝓘 := by
    intro p hp
    apply reduced p
    intro v hv
    by_contra hn
    exact dense p ⟨v,hv,hn⟩ hp
  haveI : Ideal.IsPrime 𝓘 := sourceIdealPrime21 J F cs f N e x a w hw detect
  obtain ⟨z,hz,A,B,b,nz,rest⟩ :=
    denseSourceRead21 J F cs f N e x a ξ P rep (K := K) (L := L) hc w hw dense reduced
  have strict : 𝓘 < 𝓘 ⊔ Ideal.span {B} := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have mem : B ∈ Ideal.span ({B} : Set (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))) :=
      Ideal.subset_span (Set.mem_singleton B)
    exact nz (Ideal.Quotient.eq_zero_iff_mem.mpr ((le_trans le_sup_right h) mem))
  obtain ⟨rel,decode,hit⟩ := rest
  exact ⟨z,hz,A,B,b,nz,rel,decode,strict,
    principal_base_rank (F a.1) 𝓢 (Ideal.Quotient.mk 𝓘 B) nz,hit⟩

#print axioms denseSourceClosedDrop21
end Q473Plus.Effect.FiniteProof.Lift19
