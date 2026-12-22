import Q473Plus.Effect.SectionGate
import Q473Plus.Effect.ChartFactorCode
import Q473Plus.Effect.EncodedDenCheck
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

theorem tuple_ne_zero_iff (A : J → Subalgebra K S) (h t : J → Sˣ)
    (d : ℤ × ℤ) (s : S × (∀ j, A j))
    (hs : ∀ j, s.1 * chartFactor h t d j = (s.2 j : S)) :
    s ≠ 0 ↔ s.1 ≠ 0 := by
  constructor
  · intro hn hz
    apply hn
    refine Prod.ext hz (funext fun j => Subtype.ext ?_)
    change (s.2 j : S) = 0
    rw [← hs j,hz,zero_mul]
  · exact fun h e => h (congrArg Prod.fst e)

variable [Fintype J] (test : Formula K (Fin n) → Bool)
    (H T : J → FractionPair K n) (d : ℤ × ℤ)
    (c : FractionPair K n × (J → FractionPair K n))

def tupleCoordinateTest : Bool :=
  decide (∀ j, fractionTest test
    (FractionPair.mul c.1 (chartFactorCode test H T d j)) (c.2 j) = true)

def tupleNonzeroTest : Bool :=
  tupleCoordinateTest test H T d c && !(fractionTest test c.1 (FractionPair.coeff 0))

variable (v : Fin n → S) (hz : ∀ q, test q = true ↔ chartExpression v q = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (s : S × (∀ j, A j))
    (hh : ∀ j, representsFraction v (H j) (h j : S))
    (ht : ∀ j, representsFraction v (T j) (t j : S))
    (hg : representsFraction v c.1 s.1)
    (hl : ∀ j, representsFraction v (c.2 j) (s.2 j : S))

include hz hh ht hg hl in
theorem tupleCoordinateTest_iff :
    tupleCoordinateTest test H T d c = true ↔
    ∀ j, s.1 * chartFactor h t d j = (s.2 j : S) := by
  rw [tupleCoordinateTest,decide_eq_true_eq]
  apply forall_congr'
  intro j
  exact fractionTest_eval test v hz
    (FractionPair.mul_rep hg (chartFactorCode_rep hz hh ht d j)) (hl j)

include hz hh ht hg hl in
theorem tupleNonzeroTest_iff :
    tupleNonzeroTest test H T d c = true ↔ s ∈ tupleSpace A h t d ∧ s ≠ 0 := by
  have zero : representsFraction v (FractionPair.coeff (0 : K)) 0 := by
    simpa only [map_zero] using FractionPair.coeff_rep v (0 : K)
  rw [tupleNonzeroTest,Bool.and_eq_true_iff,tupleCoordinateTest_iff test H T d c v hz A h t s hh ht hg hl,
    tuple_coordinate_iff,Bool.not_eq_true',← Bool.not_eq_true,fractionTest_eval test v hz hg zero]
  exact and_congr_right fun hs => (tuple_ne_zero_iff A h t d s hs).symm

end Q473Plus.Effect.Payload
