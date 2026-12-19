import Q473Plus.Effect.SectionCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K J S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ} [Fintype J] [Encodable J]
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)

def auxCheck (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1 ∧ fractionTest test (candidateGeneric test G F j₀ (-1,p.1) p.2)
    (FractionPair.coeff 0) ≠ true ∧ candidateCheck test G F j₀ (-1,p.1) p.2 = true)

def twistIndex (k : ℕ) := (Encodable.decode (α := J → ℕ × ℕ) k).getD 0

def twistCheck (p : ℕ × ℕ) : Bool :=
  decide (∀ j, fractionTest test (FractionPair.mul
    ((sectionCode test G F j₀ (p.1,-1) (twistIndex (J := J) p.2 j).1).2 j)
    (G j (twistIndex (J := J) p.2 j).2)) (FractionPair.coeff 1) = true)
variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))

variable [DecidableEq S]
include hz hg hf in
theorem auxCheck_eq (p : ℕ × ℕ) :
    auxCheck test G F j₀ p = decide (0 < p.1 ∧
      (localCandidate A h t enum j₀ (-1,p.1) p.2).1 ≠ 0 ∧
      ∀ j, (localCandidate A h t enum j₀ (-1,p.1) p.2).1 * chartFactor h t (-1,p.1) j =
        ((localCandidate A h t enum j₀ (-1,p.1) p.2).2 j : S)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [auxCheck,decide_eq_true_eq,ne_eq,
    fractionTest_eval test v hz (candidateGeneric_rep test G F j₀ v hz A h t enum hg hf _ _)
      (FractionPair.coeff_rep v (0 : K)),map_zero,
    candidateCheck_correct test G F j₀ v hz A h t enum hg hf]

include hz hg hf in
theorem twistCheck_eq (p : ℕ × ℕ) :
    twistCheck test G F j₀ p = decide (∀ j,
      (sectionEnum A h t enum j₀ (p.1,-1) (twistIndex (J := J) p.2 j).1).val.2 j *
      enum j (twistIndex (J := J) p.2 j).2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [twistCheck,decide_eq_true_eq,decide_eq_true_eq]
  apply forall_congr'
  intro j
  rw [fractionTest_eval test v hz (FractionPair.mul_rep
    ((sectionCode_correct test G F j₀ v hz A h t enum hg hf _ _).2 j)
    (hg j _)) (FractionPair.coeff_rep v (1 : K)),map_one]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
end Q473Plus.Effect.Payload
