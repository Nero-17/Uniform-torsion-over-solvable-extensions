import Q473Plus.Effect.ConeQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p t n : ℕ}

def coneEqual (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) :
    Query R (Fin p ⊕ Fin p) :=
  let test := fun j : Fin p → Fin p ⊕ Fin p =>
    Query.rename (Sum.elim (fun i => Sum.inr (j i)) (fun i : Fin 1 × Fin n => Sum.inl i.2)) (coneQuery one g)
  .all n (.both (.imp (test Sum.inl) (test Sum.inr)) (.imp (test Sum.inr) (test Sum.inl)))

theorem coneEqual_spec [IsAlgClosed Ω] (c : R → k) (one : R)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) (x y : Fin p → Ω) :
    holds c (coneEqual one g) (Sum.elim x y) ↔ coneIdeal c g x = coneIdeal c g y := by
  have test (v : Fin n → Ω) (j : Fin p → Fin p ⊕ Fin p) :
      holds c (Query.rename (Sum.elim (fun i => Sum.inr (j i)) (fun i : Fin 1 × Fin n => Sum.inl i.2))
        (coneQuery one g)) (Sum.elim v (Sum.elim x y)) ↔
        (fun i : Fin 1 × Fin n => v i.2) ∈ zeroLocus Ω (coneIdeal c g (Sum.elim x y ∘ j)) := by
    rw [holds_rename,← coneQuery_spec c one]
    apply iff_of_eq
    apply congrArg (holds c (coneQuery one g))
    funext i
    cases i <;> rfl
  simp only [coneEqual,holds,test]
  constructor
  · intro h
    apply ideal_eq_of_points (Ω := Ω) (coneIdeal_radical c g x) (coneIdeal_radical c g y)
    ext z
    have hv := h (fun i => z (0,i))
    have e : (fun i : Fin 1 × Fin n => z (0,i.2)) = z := by
      funext i
      rw [← show i.1 = 0 from Subsingleton.elim _ _]
    rw [e] at hv
    exact ⟨hv.1,hv.2⟩
  · intro h v
    change ((fun i : Fin 1 × Fin n => v i.2) ∈ zeroLocus Ω (coneIdeal c g x) →
        (fun i : Fin 1 × Fin n => v i.2) ∈ zeroLocus Ω (coneIdeal c g y)) ∧
      ((fun i : Fin 1 × Fin n => v i.2) ∈ zeroLocus Ω (coneIdeal c g y) →
        (fun i : Fin 1 × Fin n => v i.2) ∈ zeroLocus Ω (coneIdeal c g x))
    rw [h]
    exact ⟨id,id⟩
end Q473Plus.Effect.Atlas.Query

