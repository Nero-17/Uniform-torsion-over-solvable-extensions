import SearchLeaf19Wide
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ) {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

variable [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ}

theorem wideOccupiedZeroReady (x : WidthKey I D) (a : wideTables J x)
    (dim : wideTableZero J D F cs f N x a)
    (y : baseIndex x → AlgebraicClosure (F a.1))
    (v : pointIndex J x → AlgebraicClosure (F a.1))
    (eqs : ∀ q ∈ a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)),
      MvPolynomial.aeval (Sum.elim y v) q = 0)
    (live : MvPolynomial.aeval (Sum.elim y v)
      (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod ≠ 0) :
    let points := {w : pointIndex J x → AlgebraicClosure (F a.1) //
      (∀ q ∈ a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)),
        MvPolynomial.aeval (Sum.elim y w) q = 0) ∧
      MvPolynomial.aeval (Sum.elim y w)
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod ≠ 0}
    0 < Nat.card points ∧
    Preparation (rootCheck entry (wideRules J D (wideInsideCheck J D eB eX F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  letI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  intro points
  letI : Nonempty points := ⟨⟨v,eqs,live⟩⟩
  letI : Finite points := finite_open_fibre
    (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
    (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y (dim y)
  exact ⟨Nat.card_pos, wideZeroReady J D eB eX F cs f N z P rep x a dim⟩

#print axioms wideOccupiedZeroReady
end Q473Plus.Effect.FiniteProof.Leaf19
