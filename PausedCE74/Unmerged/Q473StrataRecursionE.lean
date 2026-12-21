import Q473StrataRecursionD
import AtlasStrat23OneCut
import CommonReadyProjection
namespace Q473Plus.Effect.FiniteProof
open Lift19 Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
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

set_option maxHeartbeats 3000000 in
theorem recursionCutE (hc : ∀ t, Function.Surjective (cs t))
    (a : wideTables J x) (q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (pol : Polynomial (MvPolynomial (Fin (bSize x)) (F a.1))) (hm : pol.Monic)
    (A : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
    (ok : good (.inr ⟨x,a.1,q :: a.2.1,a.2.2⟩))
    (drop : Prod.Lex (· < ·) (· < ·)
      (rank (.inr ⟨x,a.1,q :: a.2.1,a.2.2⟩)) (rank (.inr ⟨x,a⟩)))
    (ih : ∀ b : wideTables J x, good (.inr ⟨x,b⟩) →
      Prod.Lex (· < ·) (· < ·) (rank (.inr ⟨x,b⟩)) (rank (.inr ⟨x,a⟩)) →
      Ready (.inr ⟨x,b⟩)) :
    let u : wideTables J x := (a.1,a.2.1,q :: a.2.2)
    let B := MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) q)
    ( ∀ v : Fin (bSize x + pSize J e x) → (AlgebraicClosure (F a.1)), Raw21 (u.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (u.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ (fullEquiv J e x)) →
      (pol.map (MvPolynomial.aeval (v ∘ fun i => (fullEquiv J e x) (.inl ((bEquiv x).symm i)))).toRingHom).eval
        (MvPolynomial.aeval v A / MvPolynomial.aeval v B) = 0) →
    let g := graphPoly21 (fullEquiv J e x) (u.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (u.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
    let dst := dst21 (targetEquiv21 J e x) g
    (∀ b : Pair21 (bSize x + 1) (pSize J e x),
      b.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 →
      b.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 →
      Ready (.inr ⟨.inr (bSize x + 1,pSize J e x),a.1,b⟩)) →
    Ready (.inr ⟨x,a⟩) := by
  intro u B relation g dst child
  have mem : B ∈ (u.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).map
      (MvPolynomial.rename (fullEquiv J e x)) := by
    simp [u,B]
  obtain ⟨b,k,he,ho,read,_⟩ := recursionHitD J F cs f N e x u z P rep hc pol hm A B mem relation
  apply wideCut F J D cs f N eB eX z P rep (geometricRules proj (read21 J F cs f N e z P rep)) a q
  · exact ih _ ok drop
  · exact readyLift read (child b he ho)
#print axioms recursionCutE
end Q473Plus.Effect.FiniteProof
