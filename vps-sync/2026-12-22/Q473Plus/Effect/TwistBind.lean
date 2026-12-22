import Q473Plus.Effect.SectionScans
namespace Q473Plus.Effect.Payload
open Atlas
variable {K J S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ} [Fintype J] [Encodable J]
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))

variable [DecidableEq S]

def twistCode (hit : ∃ p, twistCheck test G F j₀ p = true) :=
  let p := pairScan (twistCheck test G F j₀) hit
  (p.1, fun j : J => sectionCode test G F j₀ (p.1,-1) (twistIndex (J := J) p.2 j).1)

open Filter
variable (onto : ∀ j, Function.Surjective (enum j))
include hz hg hf in
set_option maxHeartbeats 800000 in
theorem twistCode_correct (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j)) :
    ∃ hit : ∃ p, twistCheck test G F j₀ p = true,
      let code := twistCode test G F j₀ hit
      let result := twistScan A h t enum j₀ onto units
      result.1 = code.1 ∧ ∀ j,
        representsFraction v (code.2 j).1 (result.2.val j).val.1 ∧
        ∀ i, representsFraction v ((code.2 j).2 i) ((result.2.val j).val.2 i : S) := by
  obtain ⟨hit,degree,eq⟩ := twistCheck_agrees test G F j₀ v hz A h t enum hg hf onto units
  refine ⟨hit,degree,?_⟩
  intro j
  rw [eq j]
  let p := pairScan (twistCheck test G F j₀) hit
  exact sectionCode_correct test G F j₀ v hz A h t enum hg hf (p.1,-1)
    (twistIndex (J := J) p.2 j).1

end Q473Plus.Effect.Payload
