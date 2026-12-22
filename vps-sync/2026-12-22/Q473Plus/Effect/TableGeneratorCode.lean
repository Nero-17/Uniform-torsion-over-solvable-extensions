import Q473Plus.Effect.LocalPresentationCode
import Q473Plus.Effect.ChartEnumCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {l n : ℕ}
  (test : Formula K (Fin n) → Bool) (idx : J → Fin l)
  (P : Fin l → FractionPair K n) (G : J → FractionPair K n)

def tableGeneratorCode (j : J) : Fin (l+1) → FractionPair K n :=
  localGeneratorCode test (fun q => FractionPair.div test (P (idx j)) (P q)) (G j)

def tableFirstCode (q : Fin l) : FractionPair K n := FractionPair.inv test (P q)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (A : J → Subalgebra K S) (p : Fin l → S) (g : J → S)
  (hp : ∀ q, representsFraction v (P q) (p q))
  (hg : ∀ j, representsFraction v (G j) (g j))
  (y : ∀ j, Fin (l+1) → A j)
  (hy0 : ∀ j, (y j 0 : S) = (g j)⁻¹)
  (hys : ∀ j q, (y j q.succ : S) = p (idx j) / p q)

include hz hp hg hy0 hys in
theorem tableGeneratorCode_correct (j : J) (k : Fin (l+1)) :
    representsFraction v (tableGeneratorCode test idx P G j k) (y j k : S) := by
  cases k using Fin.cases with
  | zero =>
    rw [hy0]
    simpa only [tableGeneratorCode,localGeneratorCode,Fin.cons_zero] using
      FractionPair.inv_rep hz (hg j)
  | succ q =>
    rw [hys]
    simpa only [tableGeneratorCode,localGeneratorCode,Fin.cons_succ] using
      FractionPair.div_rep hz (hp (idx j)) (hp q)

include hz hp in
theorem tableFirstCode_correct (H : Fin l → S × (∀ j, A j))
    (he : ∀ q, (H q).1 = (p q)⁻¹) (q : Fin l) :
    representsFraction v (tableFirstCode test P q) (H q).1 := by
  rw [he]
  exact FractionPair.inv_rep hz (hp q)

include hz hp hg hy0 hys in
theorem tableEnumCode_correct [Encodable K] (j : J) (k : ℕ) :
    representsFraction v (chartEnumCode (tableGeneratorCode test idx P G j) k)
      (chartEnum (K := K) (R := ↥(A j)) (y j) k : S) :=
  chartEnumCode_correct v (A j) (y j) _
    (tableGeneratorCode_correct test idx P G v hz A p g hp hg y hy0 hys j) k
end Q473Plus.Effect.Payload
