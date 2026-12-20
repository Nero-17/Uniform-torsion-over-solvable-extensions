import SearchLeaf19Ready
import CommonWideCount

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ) {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

def wideInsideCheck (x : WidthKey I D) (a : wideTables J x) (u : Instruction (wideTables J x))
    (t : ℕ) : Bool :=
  letI := Encodable.ofEquiv _ (eB x)
  letI := Encodable.ofEquiv _ (eX x)
  letI : DecidableEq (baseIndex x) := fun i j => decidable_of_iff (eB x i = eB x j)
    (eB x).injective.eq_iff
  letI : DecidableEq (pointIndex J x) := fun i j => decidable_of_iff (eX x i = eX x j)
    (eX x).injective.eq_iff
  scopedCheck (eB x) (eX x) (fun y : wideTables J x => y.2.1) (fun y => y.2.2)
    F cs f N Prod.fst z P rep a u t

theorem wideInsideSafe (x : WidthKey I D) (a : wideTables J x) (u : Instruction (wideTables J x))
    (t : ℕ) (h : wideInsideCheck J D eB eX F cs f N z P rep x a u t = true)
    (k : ℕ) (hk : wideLocal J F cs f N x a k) :
    sampleCheck (wideLocal J F cs f N x) k u := by
  letI := Encodable.ofEquiv _ (eB x)
  letI := Encodable.ofEquiv _ (eX x)
  letI : DecidableEq (baseIndex x) := fun i j => decidable_of_iff (eB x i = eB x j)
    (eB x).injective.eq_iff
  letI : DecidableEq (pointIndex J x) := fun i j => decidable_of_iff (eX x i = eX x j)
    (eX x).injective.eq_iff
  exact scopedSafe (eB x) (eX x) (fun y : wideTables J x => y.2.1) (fun y => y.2.2)
    F cs f N Prod.fst z P rep a u t h k hk

def wideTableZero (x : WidthKey I D) (a : wideTables J x) : Prop :=
  ∀ y : baseIndex x → AlgebraicClosure (F a.1), Ring.KrullDimLE 0
    (MvPolynomial (Option (pointIndex J x)) (AlgebraicClosure (F a.1)) ⧸
      Ideal.span (fibre_equations
        (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y))

theorem wideInsideHit (x : WidthKey I D) (a : wideTables J x)
    (dim : wideTableZero J D F cs f N x a) :
    ∃ d, wideInsideCheck J D eB eX F cs f N z P rep x a (.leaf d) 0 = true := by
  haveI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  have correct : ∀ q, fieldDecision decideAtlas (z a.1) (P a.1) (rep a.1) q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → AlgebraicClosure (F a.1)) :=
    fieldDecision_correct decideAtlas _ _ _ decideAtlas_correct
  exact geometric_leaf _ (table_finite (layerCoeff F cs f N a.1) (eB x)
    (eX x) a.2.1 a.2.2 dim) _ correct

variable [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ}

theorem wideZeroReady (x : WidthKey I D) (a : wideTables J x)
    (dim : wideTableZero J D F cs f N x a) :
    Preparation (rootCheck entry (wideRules J D (wideInsideCheck J D eB eX F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  obtain ⟨d,yes⟩ := wideInsideHit J D eB eX F cs f N z P rep x a dim
  exact wideReadyLeaf (x := x) (a := a) (m := d) (t := 0) yes

#print axioms wideInsideSafe
#print axioms wideZeroReady
end Q473Plus.Effect.FiniteProof.Leaf19
