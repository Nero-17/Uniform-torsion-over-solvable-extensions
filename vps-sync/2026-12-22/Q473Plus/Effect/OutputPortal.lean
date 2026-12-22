import Q473Plus.Effect.SectionOutput
import Q473Plus.Effect.ChartFactorCode
import Q473Plus.Effect.ChartEnumCode
namespace Q473Plus.Effect.Payload
open Atlas Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J] [DecidableEq J]
    [Encodable K] [NumberField K] [DecidableEq K] {l n r : ℕ} {m : J → ℕ}
    (test : Formula K (Fin n) → Bool) (genCode : ∀ j, Fin (m j) → FractionPair K n)
    (hCode tCode : J → FractionPair K n) (j₀ : J)
    (X : Fin l → FractionPair K n)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (gens : ∀ j, Fin (m j) → A j)
    (hg : ∀ j i, representsFraction v (genCode j i) (gens j i : S))
    (hh : ∀ j, representsFraction v (hCode j) (h j : S))
    (ht : ∀ j, representsFraction v (tCode j) (t j : S))
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (H : Fin l → S) (hx : ∀ i, representsFraction v (X i) (H i))
    (hn : ∀ i, H i ≠ 0)
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0)
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ u ∈ tupleSpace A h t (b,-1), IsUnit (u.2 j))

include hz hg hh ht hx in
set_option maxHeartbeats 1000000 in
theorem outputPortal :
    let enum := fun j => chartEnum (K := K) (R := ↥(A j)) (gens j)
    let onto : ∀ j, Function.Surjective (enum j) := fun j => chartEnum_onto (gens j) (generates j)
    let G := fun j => chartEnumCode (genCode j)
    let F := chartFactorCode test hCode tCode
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
  exact sectionOutput_correct test (fun j => chartEnumCode (genCode j))
    (chartFactorCode test hCode tCode) j₀ X M v hz A h t
    (fun j => chartEnum (K := K) (R := ↥(A j)) (gens j))
    (fun j => chartEnumCode_correct v (A j) (gens j) (genCode j) (hg j))
    (chartFactorCode_rep hz hh ht) (fun j => chartEnum_onto (gens j) (generates j))
    H hx hn big units
end Q473Plus.Effect.Payload

