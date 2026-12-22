import Q473Plus.Effect.SectionSumCheck
import Q473Plus.Effect.SectionInverseCheck
import Q473Plus.Effect.TupleCoordinateTest
import Q473Plus.Effect.SectionGateCode
import Q473Plus.Effect.ChartEnumCode
import Q473Plus.Effect.TargetFractions
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J]
  [Encodable K] {l n m : ℕ} (test : Formula K (Fin n) → Bool)
  (B T : J → FractionPair K n) (X : Fin l → FractionPair K n)
  (G : J → Fin m → FractionPair K n)
  (e b c : ℕ) (s : ℕ × (J → ℕ)) (W : J → ℕ × (J → ℕ)) (inv : J → ℕ)
  (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)

def fractionTuple : FractionPair K n × (J → FractionPair K n) :=
  (targetFractionCode test s.1, fun j => chartEnumCode (G j) (s.2 j))

def fractionWitness : Bool :=
  let a := fractionTuple test G s
  let w := fun j => fractionTuple test G (W j)
  decide (0 < e ∧ tupleNonzeroTest test B T (-1,e) a = true ∧
    (∀ j, tupleCoordinateTest test B T (b,-1) (w j) = true) ∧
    sectionInverseCheck test w (fun j => chartEnumCode (G j) (inv j)) = true ∧
    sectionSumCheck test e b c X a.1 (fun j => (w j).1) U = true)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (A : J → Subalgebra K S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
  (y : ∀ j, Fin m → A j)
  (hb : ∀ j, representsFraction v (B j) (h j : S))
  (ht : ∀ j, representsFraction v (T j) (t j : S))
  (hx : ∀ i, representsFraction v (X i) (H i).1)
  (hg : ∀ j k, representsFraction v (G j k) (y j k : S))

def readTuple : S × (∀ j, A j) :=
  (targetFractionEnum v test s.1, fun j => chartEnum (K:=K) (y j) (s.2 j))

set_option maxHeartbeats 1800000 in
include hz hb ht hx hg in
theorem fractionWitness_eq [DecidableEq S] :
    fractionWitness test B T X G e b c s W inv U =
      sectionGate A h t H e b c (readTuple test s v A y)
        (fun j => readTuple test (W j) v A y) U (fun j => chartEnum (K:=K) (y j) (inv j)) := by
  let r := fun q => readTuple test q v A y
  let k := fun q => fractionTuple test G q
  have g (q) : representsFraction v (k q).1 (r q).1 := targetFractionEnum_rep v test hz q.1
  have a (q j) : representsFraction v ((k q).2 j) ((r q).2 j : S) :=
    chartEnumCode_correct v (A j) (y j) (G j) (hg j) (q.2 j)
  have hs := tupleNonzeroTest_iff test B T (-1,e) (k s) v hz A h t (r s) hb ht (g s) (a s)
  rw [tuple_coordinate_iff] at hs
  have hw := fun j => tupleCoordinateTest_iff test B T (b,-1) (k (W j)) v hz A h t
    (r (W j)) hb ht (g _) (a _)
  have hi := sectionInverseCheck_iff test (fun j => k (W j))
    (fun j => chartEnumCode (G j) (inv j)) v hz A (fun j => r (W j))
    (fun j => chartEnum (K:=K) (y j) (inv j)) (fun j => a (W j) j)
    (fun j => chartEnumCode_correct v (A j) (y j) (G j) (hg j) (inv j))
  have hu := sectionSumCheck_iff test e b c X (k s).1 (fun j => (k (W j)).1) U v hz
    (fun i => (H i).1) (r s).1 (fun j => (r (W j)).1) hx (g s) (fun j => g _)
  apply Bool.eq_iff_iff.mpr
  unfold fractionWitness sectionGate
  simp only [decide_eq_true_eq]
  exact (and_congr Iff.rfl (and_congr hs (and_congr (forall_congr' hw) (and_congr hi hu)))).trans
    (and_congr Iff.rfl and_assoc)
end Q473Plus.Effect.Payload
