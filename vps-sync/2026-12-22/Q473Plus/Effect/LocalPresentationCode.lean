import Q473Plus.Effect.LocalProgram
import Q473Plus.Effect.PortalBind

namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {l n : ℕ} (test : Formula K (Fin n) → Bool)
    (X : Fin l → FractionPair K n) (U : FractionPair K n)

def localGeneratorCode : Fin (l+1) → FractionPair K n :=
  Fin.cons (α := fun _ => FractionPair K n) (FractionPair.inv test U) X

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)

include hz in
theorem localPresentationBind
    (A B : Subalgebra K S) (x : Fin l → S) (b : B) (nz : (b : S) ≠ 0)
    (hB : B = Algebra.adjoin K (Set.range x))
    (hA : A = Algebra.adjoin K (insert (b : S)⁻¹ (B : Set S)))
    (E : List (Formula K (Fin l))) (rel : relations x E)
    (hx : ∀ i, representsFraction v (X i) (x i))
    (hu : representsFraction v U (b : S)) :
    ∃ hit : ∃ p, portalUnitCheck test X U p = true,
      (∀ i, representsFraction v (localGeneratorCode test X U i)
        (((localPresentation A B x b nz hB hA E rel).1 i) : S)) ∧
      (localPresentation A B x b nz hB hA E rel).2.val =
        refineEquations E (expressionScan (portalUnitCheck test X U) hit) := by
  have eq : portalUnitCheck test X U = fun p => decide (chartExpression x p = (b : S)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact fractionTest_eval test v hz (FractionPair.subst_rep hx p) hu
  obtain ⟨hit,he⟩ := expressionCheck_agrees x b.val (by rw [← hB]; exact b.property) _ eq
  refine ⟨hit,?_,congrArg (refineEquations E) he⟩
  intro i
  rw [(localPresentation A B x b nz hB hA E rel).2.property.1 i]
  cases i using Fin.cases with
  | zero => simpa only [localGeneratorCode,Fin.cons_zero] using FractionPair.inv_rep hz hu
  | succ j => simpa only [localGeneratorCode,Fin.cons_succ] using hx j

end Q473Plus.Effect.Payload

