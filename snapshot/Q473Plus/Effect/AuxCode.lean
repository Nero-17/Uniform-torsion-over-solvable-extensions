import Q473Plus.Effect.AuxBind

namespace Q473Plus.Effect.Payload
open Atlas
variable {K J S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ} [Fintype J] [Encodable J]
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))
    [DecidableEq S] (onto : ∀ j, Function.Surjective (enum j))

def auxCode (hit : ∃ p, auxCheck test G F j₀ p = true) :=
  let p := pairScan (auxCheck test G F j₀) hit
  let c := candidateGeneric test G F j₀ (-1,p.1) p.2
  (p.1,c,fun j => FractionPair.mul c (F (-1,p.1) j))

include hz hg hf in
set_option maxHeartbeats 800000 in
theorem auxCode_correct (existsSection : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    ∃ hit : ∃ p, auxCheck test G F j₀ p = true,
      let code := auxCode test G F j₀ hit
      let s := (auxiliaryScan A h t enum onto j₀ existsSection).val
      s.1 = code.1 ∧ representsFraction v code.2.1 s.2.1 ∧
      ∀ j, representsFraction v (code.2.2 j) (s.2.2 j : S) := by
  obtain ⟨hit,deg,gen,loc⟩ := auxBind test G F j₀ v hz A h t enum hg hf onto existsSection
  refine ⟨hit,deg,gen,?_⟩
  intro j
  let s := (auxiliaryScan A h t enum onto j₀ existsSection).val
  have eq : (s.2.2 j : S) = s.2.1 * chartFactor h t (-1,s.1) j := by
    obtain ⟨u,hu⟩ := (auxiliaryScan A h t enum onto j₀ existsSection).property.2.1
    change _ = s.2 at hu
    rw [← hu]
    rfl
  change representsFraction v _ (s.2.2 j : S)
  rw [eq]
  exact loc j

end Q473Plus.Effect.Payload

