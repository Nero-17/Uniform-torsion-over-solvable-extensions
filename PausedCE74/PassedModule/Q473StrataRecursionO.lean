import Q473StrataPointsM
import AtlasStrat22Rank
import SearchLeaf19Wide
namespace Q473Plus.Effect.FiniteProof
open Leaf19 Extend19 Payload Payload.GeometricFamily Strat22 TopologicalSpace

theorem recursionNoLowerO (p : ℕ × ℕ) :
    ¬ Prod.Lex (· < ·) (· < ·) p (0,0) := by
  intro h
  cases h with
  | left _ _ lt => exact Nat.not_lt_zero _ lt
  | right _ lt => exact Nat.not_lt_zero _ lt

private theorem recursionVoidO (X : Type*) [TopologicalSpace X]
    (h : topologicalKrullDim X < 0) : IsEmpty X := by
  refine ⟨fun x => ?_⟩
  letI : Nonempty (IrreducibleCloseds X) :=
    ⟨⟨closure ({x} : Set X),isIrreducible_singleton.closure,isClosed_closure⟩⟩
  unfold topologicalKrullDim at h
  exact (not_lt_of_ge Order.krullDim_nonneg) h

theorem recursionEmptyAtZeroO {k : Type} [Field k] {G : GeometricFamily k}
    (g : Good G) (zero : (size G).1 = 0) (u : G.B) (hu : u ∈ G.base) :
    IsEmpty ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u})) := by
  obtain ⟨⟨A,r,d,bd,fd⟩,e,_,eq⟩ := attained g
  change A = G at e
  subst A
  have hr : r = 0 := (congrArg Prod.fst eq).trans zero
  have h := fd u hu
  rw [hr] at h
  exact recursionVoidO _ (by simpa using h)

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}

theorem recursionZeroLeafO (x : WidthKey I D) (a : wideTables J x)
    (zero : rank (.inr ⟨x,a⟩) = (0,0))
    (cert : ∀ y : baseIndex x → AlgebraicClosure (F a.1),
      let L := Ideal.span (fibre_equations
        (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)
      ∃ (d : AlgebraicClosure (F a.1)) (u : MvPolynomial (Option (pointIndex J x))
          (AlgebraicClosure (F a.1))), u * MvPolynomial.C d - 1 ∈ L ∧ d = 0) :
    (∀ p : ℕ × ℕ, ¬ Prod.Lex (· < ·) (· < ·) p (rank (.inr ⟨x,a⟩))) ∧
    Preparation (rootCheck entry (wideRules J D (wideInsideCheck J D eB eX F cs f N z P rep) cross))
      good rank (rank (.inr ⟨x,a⟩)) (.inr ⟨x,a⟩) := by
  constructor
  · rw [zero]
    exact recursionNoLowerO
  · apply wideZeroReady J D eB eX F cs f N z P rep x a
    intro y
    obtain ⟨d,u,h,hd⟩ := cert y
    exact principalEquationEmptyDimension _ d u h hd

#print axioms recursionEmptyAtZeroO
#print axioms recursionZeroLeafO
end Q473Plus.Effect.FiniteProof
