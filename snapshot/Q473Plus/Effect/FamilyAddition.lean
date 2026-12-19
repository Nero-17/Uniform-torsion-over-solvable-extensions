import Q473Plus.Effect.QuerySpecialization
import Q473Plus.Effect.AdditionTestIff
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def familyAddition (one : R) (P : Query R (I ⊕ Fin r)) (G : Query R (I ⊕ Fin 3 × Fin r)) :
    Query R I :=
  realize (additionTest (.inl one) (specialize P) (specialize G)) Empty.elim

theorem familyAddition_spec (one : R) (P : Query R (I ⊕ Fin r)) (G : Query R (I ⊕ Fin 3 × Fin r))
    (c : R → k) (x : I → Ω) (S : Set (Fin r → Ω))
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P (Sum.elim x v)) :
    holds c (familyAddition one P G) x ↔
      ∃ A : AddCommGroup S, ∀ a b : S, ∀ u : Fin r → Ω, normalized u →
        (holds c G (Sum.elim x (triple a.val b.val u)) ↔ (a + b).val = u) := by
  classical
  let d := familyCoeff c x
  let solver := fun q : Query (R ⊕ I) Empty => decide (holds d q (Empty.elim : Empty → Ω))
  have correct : ∀ q, solver q = true ↔ holds d q (Empty.elim : Empty → Ω) :=
    fun _ => decide_eq_true_iff
  have hp (v) : v ∈ S ↔ normalized v ∧ holds d (specialize P) v :=
    (points v).trans (and_congr Iff.rfl (specialize_spec P c x v).symm)
  rw [familyAddition,realize_spec,show x ∘ (Empty.elim : Empty → I) = Empty.elim from
    funext fun i => i.elim,← correct,additionTest_iff _ _ _ d solver correct S hp]
  simp only [d,specialize_spec]
end Q473Plus.Effect.Atlas.Query
