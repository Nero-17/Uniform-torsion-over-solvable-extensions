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
variable (onto : ∀ j, Function.Surjective (enum j))
include hz hg hf in
set_option maxHeartbeats 800000 in
theorem auxBind (existsSection : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    ∃ hit : ∃ p, auxCheck test G F j₀ p = true,
      let p := pairScan (auxCheck test G F j₀) hit
      let s := (auxiliaryScan A h t enum onto j₀ existsSection).val
      let c := candidateGeneric test G F j₀ (-1,p.1) p.2
      s.1 = p.1 ∧ representsFraction v c s.2.1 ∧
      ∀ j, representsFraction v (FractionPair.mul c (F (-1,p.1) j))
        (s.2.1 * chartFactor h t (-1,s.1) j) := by
  obtain ⟨hit,deg,gen⟩ := auxCheck_agrees test G F j₀ v hz A h t enum hg hf onto existsSection
  refine ⟨hit,deg,?_,?_⟩
  · rw [gen]
    exact candidateGeneric_rep test G F j₀ v hz A h t enum hg hf _ _
  · intro j
    rw [deg,gen]
    exact FractionPair.mul_rep (candidateGeneric_rep test G F j₀ v hz A h t enum hg hf _ _) (hf _ j)
end Q473Plus.Effect.Payload
