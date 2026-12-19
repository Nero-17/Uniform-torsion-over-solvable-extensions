import Q473Plus.Effect.TargetOutput
import Q473Plus.Effect.AuxCode
import Q473Plus.Effect.TwistBind
namespace Q473Plus.Effect.Payload
open Atlas Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J] [DecidableEq J]
    [Encodable K] [NumberField K] [DecidableEq K] {l n r : ℕ}
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)
    (X : Fin l → FractionPair K n)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))
    (onto : ∀ j, Function.Surjective (enum j))
    (H : Fin l → S) (hx : ∀ i, representsFraction v (X i) (H i))
    (hn : ∀ i, H i ≠ 0)
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0)
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ u ∈ tupleSpace A h t (b,-1), IsUnit (u.2 j))

include hz hg hf hx in
set_option maxHeartbeats 1000000 in
theorem sectionOutput_correct :
    let aux := auxiliaryScan A h t enum onto j₀ big
    let tw := twistScan A h t enum j₀ onto units
    let T := fun j => (tw.2.val j).val
    let s := aux.val.2
    let a := aux.val.1
    let b := tw.1
    ∀ reg : ∀ i j q, s.1 * (H i * (T j).1 ^ a) / H q ^ (b*a) ∈
        Algebra.adjoin K ((fun z => z / H q) '' (Submodule.span K (Set.range H) : Set S)),
      let sol := targetScan (K := K) (b := b) aux.property.1 H hn s.1 (fun j => (T j).1) reg
      ∃ ah : ∃ p, auxCheck test G F j₀ p = true,
      ∃ th : ∃ p, twistCheck test G F j₀ p = true,
        let ac := auxCode test G F j₀ ah
        let tc := twistCode test G F j₀ th
        let Y := fun j => (tc.2 j).1
        ∃ hit : ∃ p, targetCheck test tc.1 ac.1 X ac.2.1 Y p = true,
          a = ac.1 ∧ b = tc.1 ∧
          targetOutput test X ac.2.1 Y M tc.1 ac.1 hit =
            (sol.1,targetThreshold (a := a) (b := b) (c := sol.1) sol.2.val M) ∧
          representsFraction v ac.2.1 s.1 ∧
          (∀ i, representsFraction v (ac.2.2 i) (s.2 i : S)) ∧
          ∀ j, representsFraction v (Y j) (T j).1 ∧
            ∀ i, representsFraction v ((tc.2 j).2 i) ((T j).2 i : S) := by
  intro aux tw T s a b reg sol
  obtain ⟨ah,ea,hs,hl⟩ := auxCode_correct test G F j₀ v hz A h t enum hg hf onto big
  obtain ⟨th,eb,ht⟩ := twistCode_correct test G F j₀ v hz A h t enum hg hf onto units
  let ac := auxCode test G F j₀ ah
  let tc := twistCode test G F j₀ th
  obtain ⟨hit,e⟩ := targetOutput_correct test X ac.2.1 (fun j => (tc.2 j).1) M v hz
    H s.1 (fun j => (T j).1) hx hs (fun j => (ht j).1) b a tc.1 ac.1 eb ea aux.property.1 hn reg
  exact ⟨ah,th,hit,ea,eb,e,hs,hl,ht⟩
end Q473Plus.Effect.Payload

