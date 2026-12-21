import Q473StrataRecursionG
import CommonCurrentTest
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query IntermediateField Lift19 Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    {w : I → ℕ} (e : ∀ i, J i ≃ Fin (w i))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : WidthKey I D}

variable (a : wideTables J x)
variable {L : Type} [Ideal.IsPrime (equationIdeal21 J F cs f N e x a)] [Field L]
    [Algebra (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [IsFractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L]
set_option maxHeartbeats 4000000 in
theorem recursionCurrentH {C : Type} [Encodable C]
    (diagram : ∀ u : wideNode J D, wideNode J D → List (wideNode J D) → C → Diagram (F u.2.1))
    (trace : wideNode J D → wideNode J D → List (wideNode J D) → C → Bool)
    (decoder : proj = Project19.read (currentTest F z P rep (fun u : wideNode J D => u.2.1) diagram trace)) {K : Type} [Field K] [CharZero K] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) K] [IsFractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)) K]
    [Algebra K L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (same : limit = rank (.inr ⟨x,a⟩)) : ∃ θ : algebraicClosure K L, K⟮θ⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ≠ 0 ∧ θ.val * algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) = algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        (good (.inr ⟨x,a.1,b :: a.2.1,a.2.2⟩) →
        Prod.Lex (· < ·) (· < ·) (rank (.inr ⟨x,a.1,b :: a.2.1,a.2.2⟩)) (rank (.inr ⟨x,a⟩)) →
        ∀ (cert : C) (base : wideNode J D) (fibres : List (wideNode J D)),
          trace ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ base fibres cert = true →
          (diagram ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ base fibres cert).tests.Valid fibres.length →
          (∀ y ∈ base :: fibres, good (.inr y) ∧
            Prod.Lex (· < ·) (· < ·) (rank (.inr y)) (rank (.inr ⟨x,a⟩))) →
          (Preparation (rootCheck entry (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) (geometricRules proj (read21 J F cs f N e z P rep)))) good rank limit) (.inr ⟨x,a⟩)) := by
  subst limit
  obtain ⟨θ,gen,A,B,b,nz,rel,den,rest⟩ :=
    recursionProjectionG (F := F) (J := J) (D := D) (cs := cs) (f := f) (N := N)
      (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep) (e := e) (proj := proj)
      (entry := entry) (good := good) (rank := rank) (limit := rank (.inr ⟨x,a⟩))
      (a := a) (K := K) (L := L) hc rfl
  refine ⟨θ,gen,A,B,b,nz,rel,den,?_⟩
  obtain ⟨t,he,ho,join⟩ := rest
  refine ⟨t,he,ho,?_⟩
  intro ok drop cert base fibres tr valid low
  refine join ok drop (Encodable.encode (base,fibres,cert)) base fibres ?_ low
  rw [decoder]
  exact read_emit _ _ _ _ _ ((currentTest_spec F z P rep (fun u : wideNode J D => u.2.1)
    diagram trace _ base fibres cert).mpr ⟨tr,valid⟩)
#print axioms recursionCurrentH
end Q473Plus.Effect.FiniteProof
