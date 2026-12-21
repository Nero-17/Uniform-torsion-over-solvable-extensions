import Q473StrataLiftE
import Q473StrataRecursionD
import AtlasStrat23OneCut
import CommonReadyProjection
namespace Q473Plus.Effect.FiniteProof
open IntermediateField Lift19 Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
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

local notation "Ready" => Preparation (rootCheck entry (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) (geometricRules proj (read21 J F cs f N e z P rep)))) good rank limit

variable (a : wideTables J x)
local notation "𝓘" => equationIdeal21 J F cs f N e x a
local notation "𝓢" => (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ 𝓘)
local notation "𝓡" => RingHom.range (baseCoordinates21 J F cs f N e x a)
variable {L : Type} [Ideal.IsPrime 𝓘] [Field L]
    [Algebra 𝓢 L] [IsFractionRing 𝓢 L] [Algebra 𝓡 L] [IsScalarTower 𝓡 𝓢 L]
set_option maxHeartbeats 4000000 in
theorem recursionRangeF {K : Type} [Field K] [CharZero K] [Algebra 𝓡 K] [IsFractionRing 𝓡 K]
    [Algebra K L] [IsScalarTower 𝓡 K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    : ∃ θ : algebraicClosure K L, K⟮θ⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk 𝓘 B ≠ 0 ∧ θ.val * algebraMap 𝓢 L (Ideal.Quotient.mk 𝓘 B) = algebraMap 𝓢 L (Ideal.Quotient.mk 𝓘 A) ∧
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
        (∀ u : wideTables J x, good (.inr ⟨x,u⟩) →
          Prod.Lex (· < ·) (· < ·) (rank (.inr ⟨x,u⟩)) (rank (.inr ⟨x,a⟩)) →
          Ready (.inr ⟨x,u⟩)) →
        Ready (.inr ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩) →
        Ready (.inr ⟨x,a⟩)) := by
  obtain ⟨θ,gen,A,B,b,nonzero,ratio,den,t,eqs,opens,j,d,read,_⟩ :=
    rangeRead21 J F cs f N e x a z P rep (K := K) (L := L) hc
  refine ⟨θ,gen,A,B,b,nonzero,ratio,den,t,eqs,opens,?_⟩
  intro ok drop ih child
  apply wideCut F J D cs f N eB eX z P rep (geometricRules proj (read21 J F cs f N e z P rep)) a b
  · exact ih _ ok drop
  · exact readyLift read child
#print axioms recursionRangeF
end Q473Plus.Effect.FiniteProof
