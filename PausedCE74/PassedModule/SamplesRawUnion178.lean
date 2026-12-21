import SearchLeaf19Root
import SearchLeaf19Ideal

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r n : ℕ}
    (enc : ℕ → K) (E : Fin n → List (EquationCode (Fin p ⊕ Fin r)))
    (g : Fin n → EquationCode (Fin p ⊕ Fin r))

def rawUnion178 : Query K (Fin r ⊕ Fin p) :=
  rowNeg 1 (eachQuery 1 fun j : Fin n =>
    rowNeg 1 (rootQuery 0 1 enc (Equiv.refl (Fin r)) (E j) (g j)))

def rawPiece178 (j : Fin n) (z : Fin p → Ω) (v : Fin r → Ω) : Prop :=
  (∀ q ∈ (E j).map (decodeEquation enc),
    MvPolynomial.aeval (Sum.elim z v) q = 0) ∧
  MvPolynomial.aeval (Sum.elim z v) (decodeEquation enc (g j)) ≠ 0

theorem rawUnion178_spec (z : Fin p → Ω) (v : Fin r → Ω) :
    holds id (rawUnion178 enc E g) (Sum.elim v z) ↔ ∃ j, rawPiece178 enc E g j z v := by
  classical
  unfold rawUnion178
  rw [rowNeg_spec id (1 : K) rfl,eachQuery_spec]
  simp only [rowNeg_spec id (1 : K) rfl,not_forall,not_not]
  apply exists_congr
  intro j
  exact rootQuery_spec (0 : K) 1 enc id rfl rfl (Equiv.refl (Fin r)) (E j) (g j) z v

theorem rawLift178 {X : Type*} (z : Fin p → K) (v : X → Fin r → K)
    (inj : Function.Injective v)
    (mem : ∀ x, ∃ j,
      (∀ q ∈ (E j).map (decodeEquation enc), MvPolynomial.eval (Sum.elim z (v x)) q = 0) ∧
      MvPolynomial.eval (Sum.elim z (v x)) (decodeEquation enc (g j)) ≠ 0) :
    ∃ (w : Fin p → Ω) (u : X → Fin r → Ω),
      Function.Injective u ∧ ∀ x, ∃ j, rawPiece178 enc E g j w (u x) := by
  refine ⟨algebraMap K Ω ∘ z,fun x => algebraMap K Ω ∘ v x,?_,?_⟩
  · intro x y eq
    exact inj (funext fun i => (algebraMap K Ω).injective (congrFun eq i))
  intro x
  obtain ⟨j,closed,op⟩ := mem x
  refine ⟨j,?_⟩
  have eq : Sum.elim (algebraMap K Ω ∘ z) (algebraMap K Ω ∘ v x) =
      algebraMap K Ω ∘ Sum.elim z (v x) := by
    funext i
    cases i <;> rfl
  unfold rawPiece178
  rw [eq]
  constructor
  · intro q hq
    rw [sample_eval,closed q hq,map_zero]
  · rw [sample_eval]
    exact fun h => op ((algebraMap K Ω).injective (h.trans (map_zero _).symm))

def noExtra178 (r : ℕ) : (Fin r ⊕ Fin 0) ≃ Fin r where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by
    intro i
    cases i with
    | inl i => rfl
    | inr j => exact Fin.elim0 j
  right_inv := fun _ => rfl

#print axioms rawUnion178_spec
#print axioms rawLift178
end Q473Plus.Effect.FiniteProof.Leaf19
