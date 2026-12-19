import Q473Plus.Effect.UnitExists
import Q473Plus.Effect.QuerySubst
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Matrix
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p : ℕ}

def translationTest (one : R) (a : Fin r → Fin r → I) (base : Fin p → I) (mark : Fin r → I)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) :
    Query R I :=
  .all r (.imp (.both
    (.atom (.neg (matrixAll one fun i => .zero (.var (.inl i)))))
    (rename (Sum.elim (Sum.inr ∘ base) (fun j => Sum.inl j.2)) variety))
    (substitute (Sum.elim (fun j => .var (.inr (base j))) fun j =>
      if j.1 = 0 then .var (.inl j.2)
      else if j.1 = 1 then .var (.inr (mark j.2))
      else matrixSum one fun l => .mul (.var (.inr (a j.2 l))) (.var (.inl l))) graph))

def triple (u v w : Fin r → Ω) (j : Fin 3 × Fin r) :=
  if j.1 = 0 then u j.2 else if j.1 = 1 then v j.2 else w j.2

theorem translationTest_spec (c : R → k) (one : R) (a : Fin r → Fin r → I)
    (base : Fin p → I) (mark : Fin r → I) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) (x : I → Ω) :
    holds c (translationTest one a base mark variety graph) x ↔
      ∀ u : Fin r → Ω, u ≠ 0 ∧ holds c variety (Sum.elim (x ∘ base) (fun j => u j.2)) →
        holds c graph (Sum.elim (x ∘ base)
          (triple u (x ∘ mark) ((Matrix.of fun i j => x (a i j)) *ᵥ u))) := by
  rw [translationTest,holds]
  apply forall_congr'
  intro u
  rw [holds,holds,holds,Test.holds,matrixAll_spec,holds_rename,holds_substitute]
  apply imp_congr
  · apply and_congr
    · simp [Test.holds,Formula.poly,funext_iff]
    · apply iff_of_eq
      apply congrArg (holds c variety)
      funext j
      cases j <;> rfl
  · apply iff_of_eq
    apply congrArg (holds c graph)
    funext j
    rcases j with j|⟨i,l⟩
    · simp [Formula.poly]
    · fin_cases i <;> simp [triple,Formula.poly,matrixSum_spec,Matrix.mulVec,dotProduct]
end Q473Plus.Effect.Atlas.Query
