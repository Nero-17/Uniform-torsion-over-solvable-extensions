import Q473Plus.Effect.PresentedEquality
import Q473Plus.Effect.AssignmentGate
import Q473Plus.Effect.QuerySubst

namespace Q473Plus.Effect.Payload
open Atlas
variable {L R A : Type} [Field L] [CommRing R] [Algebra L R] {d p : ℕ}

theorem assignment_subst (y : Fin p → R) (G : Fin d → Formula L (Fin p))
    (q : Formula L (Fin d)) :
    chartExpression y (q.substitute G) =
      chartExpression (fun i => chartExpression y (G i)) q := by
  induction q <;> simp_all [Formula.substitute,chartExpression]

variable [IsReduced R] [Encodable L] [DecidableEq L]

def presentedAssignment (eqs : List (Formula L (Fin d)))
    (y : Fin p → R) (E : List (Formula L (Fin p))) (rel : relations y E)
    (G : Fin d → Formula L (Fin p)) : Bool :=
  eqs.all fun q => (presentedEquality y E rel (q.substitute G) (.coeff 0)).val

theorem presentedAssignment_eq [DecidableEq R] (eqs : List (Formula L (Fin d)))
    (y : Fin p → R) (E : List (Formula L (Fin p))) (rel : relations y E)
    (G : Fin d → Formula L (Fin p)) :
    presentedAssignment eqs y E rel G = assignmentGate eqs y G := by
  apply Bool.eq_iff_iff.mpr
  simp only [presentedAssignment,assignmentGate,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  rw [(presentedEquality y E rel (q.substitute G) (.coeff 0)).property,assignment_subst]
  simp [chartExpression]

theorem presentedAssignment_iff [CommRing A] [Algebra L A]
    (x : Fin d → A) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (present : relations x eqs)
    (y : Fin p → R) (E : List (Formula L (Fin p))) (rel : relations y E)
    (G : Fin d → Formula L (Fin p)) :
    presentedAssignment eqs y E rel G = true ↔
      ∃! σ : A →ₐ[L] R, ∀ i, σ (x i) = chartExpression y (G i) := by
  classical
  rw [presentedAssignment_eq]
  exact assignmentGate_iff x span eqs present y G

theorem presentedAssignment_complete [CommRing A] [Algebra L A]
    (x : Fin d → A) (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Formula L (Fin d))) (present : relations x eqs)
    (y : Fin p → R) (full : Algebra.adjoin L (Set.range y) = ⊤)
    (E : List (Formula L (Fin p))) (rel : relations y E) (σ : A →ₐ[L] R) :
    ∃ code : ℕ, let G := (Encodable.decode (α := Fin d → Formula L (Fin p)) code).getD (fun _ => .coeff 0)
                presentedAssignment eqs y E rel G = true ∧
                  ∀ i, σ (x i) = chartExpression y (G i) := by
  classical
  obtain ⟨code,h⟩ := assignmentGate_complete x span eqs present y full σ
  exact ⟨code,by simpa only [presentedAssignment_eq] using h⟩

end Q473Plus.Effect.Payload
