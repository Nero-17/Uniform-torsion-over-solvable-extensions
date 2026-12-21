import Q473StrataLiftF
namespace Q473Plus.Effect.FiniteProof.Lift19
open IntermediateField Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)
variable [Ideal.IsPrime (equationIdeal21 J F cs f N e x a)]
variable [CharZero (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)))] [Algebra (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a))) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)))] [Algebra.EssFiniteType (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a))) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)))]

theorem properDenominatorRead21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (P : ℕ → Coeff)
    (rep : ∀ t, Payload.Represents (P t) (ξ t)) (hc : ∀ t, Function.Surjective (cs t))
    (comm : ∀ p : (RingHom.range (baseCoordinates21 J F cs f N e x a)), algebraMap (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a))) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) (algebraMap (RingHom.range (baseCoordinates21 J F cs f N e x a)) (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a))) p) =
      algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) (p : (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))))
    (openRows : ∀ p ∈ a.2.2.map (decodeEquation (layerCoeff F cs f N a.1)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) (MvPolynomial.rename (fullEquiv J e x) p) ≠ 0)
    : ∃ z : algebraicClosure (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a))) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))), (FractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)))⟮z⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ≠ 0 ∧ z.val * algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) = algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) (FractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      (let U : Set (PrimeSpectrum (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) := {y | ∀ p ∈ a.2.2.map
          (decodeEquation (layerCoeff F cs f N a.1)),
          Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) (MvPolynomial.rename (fullEquiv J e x) p) ∉ y.asIdeal}
       let Z := PrimeSpectrum.zeroLocus ({Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B} : Set (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)))
       IsClosed Z ∧ U ∩ Z ⊂ U) ∧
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
  obtain ⟨z,hz,A,B,b,nz,rel,dec,rest⟩ :=
    fractionRead21 J F cs f N e x a ξ P rep hc comm
  refine ⟨z,hz,A,B,b,nz,rel,dec,?_,rest⟩
  let η : PrimeSpectrum (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) := ⟨⊥, inferInstance⟩
  have inside : ∀ p ∈ a.2.2.map (decodeEquation (layerCoeff F cs f N a.1)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) (MvPolynomial.rename (fullEquiv J e x) p) ∉ η.asIdeal := by
    intro p hp mem
    exact openRows p hp (Ideal.mem_bot.mp mem)
  refine ⟨PrimeSpectrum.isClosed_zeroLocus _, Set.inter_subset_left, ?_⟩
  intro h
  have hη : η ∈ PrimeSpectrum.zeroLocus ({Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B} : Set (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) := (@h η inside).2
  have mem : Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ∈ η.asIdeal :=
    hη (show Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ∈ ({Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B} : Set (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a))) by simp)
  exact nz (Ideal.mem_bot.mp mem)

#print axioms properDenominatorRead21
end Q473Plus.Effect.FiniteProof.Lift19


