import Q473Plus.Effect.EncodedDenCheck
import Q473Plus.Effect.TwistScan
import Q473Plus.Effect.AuxiliaryScan
namespace Q473Plus.Effect.Payload
open Atlas
variable {K J S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ} [Fintype J] [Encodable J]
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)

def candidateLocal (k : ℕ) (j : J) : FractionPair K n :=
  G j (((Encodable.decode (α := J → ℕ) k).getD 0) j)

def candidateGeneric (d : ℤ × ℤ) (k : ℕ) : FractionPair K n :=
  FractionPair.div test (candidateLocal G k j₀) (F d j₀)

def candidateCheck (d : ℤ × ℤ) (k : ℕ) : Bool :=
  decide (∀ j, fractionTest test (FractionPair.mul (candidateGeneric test G F j₀ d k)
    (F d j)) (candidateLocal G k j) = true)

def sectionCode (d : ℤ × ℤ) (k : ℕ) : FractionPair K n × (J → FractionPair K n) :=
  if candidateCheck test G F j₀ d k then (candidateGeneric test G F j₀ d k,candidateLocal G k)
  else (FractionPair.coeff 0,fun _ => FractionPair.coeff 0)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))

include hz hg hf in
theorem candidateGeneric_rep (d : ℤ × ℤ) (k : ℕ) :
    representsFraction v (candidateGeneric test G F j₀ d k)
      (localCandidate A h t enum j₀ d k).1 :=
  FractionPair.div_rep hz (hg j₀ _) (hf d j₀)

include hz hg hf in
theorem candidateCheck_correct (d : ℤ × ℤ) (k : ℕ) :
    candidateCheck test G F j₀ d k = true ↔
      ∀ j, (localCandidate A h t enum j₀ d k).1 * chartFactor h t d j =
        ((localCandidate A h t enum j₀ d k).2 j : S) := by
  rw [candidateCheck,decide_eq_true_eq]
  apply forall_congr'
  intro j
  exact fractionTest_eval test v hz
    (FractionPair.mul_rep (candidateGeneric_rep test G F j₀ v hz A h t enum hg hf d k) (hf d j))
    (hg j (((Encodable.decode (α := J → ℕ) k).getD 0) j))

include hz hg hf in
theorem sectionCode_correct [DecidableEq S] (d : ℤ × ℤ) (k : ℕ) :
    representsFraction v (sectionCode test G F j₀ d k).1 (sectionEnum A h t enum j₀ d k).val.1 ∧
    ∀ j, representsFraction v ((sectionCode test G F j₀ d k).2 j)
      ((sectionEnum A h t enum j₀ d k).val.2 j : S) := by
  unfold sectionCode sectionEnum
  dsimp only
  have eq := candidateCheck_correct test G F j₀ v hz A h t enum hg hf d k
  by_cases hh : candidateCheck test G F j₀ d k = true
  · rw [if_pos hh,dif_pos (eq.mp hh)]
    exact ⟨candidateGeneric_rep test G F j₀ v hz A h t enum hg hf d k,
      fun j => hg j (((Encodable.decode (α := J → ℕ) k).getD 0) j)⟩
  · rw [if_neg hh,dif_neg (mt eq.mpr hh)]
    have zero : representsFraction v (FractionPair.coeff (0 : K)) (0 : S) := by
      simpa using FractionPair.coeff_rep v (0 : K)
    exact ⟨zero,fun _ => zero⟩

end Q473Plus.Effect.Payload
