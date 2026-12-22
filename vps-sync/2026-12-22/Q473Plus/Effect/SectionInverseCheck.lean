import Q473Plus.Effect.EncodedDenCheck
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] {n : ℕ}
    (test : Formula K (Fin n) → Bool)
    (W : J → FractionPair K n × (J → FractionPair K n)) (inv : J → FractionPair K n)

def sectionInverseCheck : Bool :=
  decide (∀ j, fractionTest test (FractionPair.mul ((W j).2 j) (inv j))
    (FractionPair.coeff (1 : K)) = true)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (T : J → S × (∀ j, A j)) (u : ∀ j, A j)
    (hw : ∀ j, representsFraction v ((W j).2 j) ((T j).2 j : S))
    (hu : ∀ j, representsFraction v (inv j) (u j : S))

include hz hw hu in
theorem sectionInverseCheck_iff :
    sectionInverseCheck test W inv = true ↔ ∀ j, (T j).2 j * u j = 1 := by
  rw [sectionInverseCheck,decide_eq_true_eq]
  apply forall_congr'
  intro j
  have one : representsFraction v (FractionPair.coeff (1 : K)) (1 : S) := by
    simpa using FractionPair.coeff_rep v (1 : K)
  rw [fractionTest_eval test v hz (FractionPair.mul_rep (hw j) (hu j)) one]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

include hz hw hu in
theorem sectionInverseCheck_eq [DecidableEq S] :
    sectionInverseCheck test W inv = decide (∀ j, (T j).2 j * u j = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact sectionInverseCheck_iff test W inv v hz A T u hw hu
end Q473Plus.Effect.Payload
