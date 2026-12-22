import Q473Plus.Effect.TwistBind
import Q473Plus.Effect.ChartFactorCode
import Q473Plus.Effect.ChartEnumCode
namespace Q473Plus.Effect.Payload
open Atlas Filter
variable {K J S : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    [Fintype J] [Encodable J] [DecidableEq S] {n : ℕ} {l : J → ℕ}

theorem twistPortal (test : Formula K (Fin n) → Bool)
    (G : ∀ j, Fin (l j) → FractionPair K n) (H T : J → FractionPair K n) (j₀ : J)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (gens : ∀ j, Fin (l j) → A j)
    (hg : ∀ j i, representsFraction v (G j i) (gens j i : S))
    (hh : ∀ j, representsFraction v (H j) (h j : S))
    (ht : ∀ j, representsFraction v (T j) (t j : S))
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ w ∈ tupleSpace A h t (b,-1), IsUnit (w.2 j)) :
    let enum := fun j => chartEnum (K := K) (R := ↥(A j)) (gens j)
    let g := fun j => chartEnumCode (G j)
    let f := chartFactorCode test H T
    ∃ hit : ∃ p, twistCheck test g f j₀ p = true,
      let code := twistCode test g f j₀ hit
      let result := twistScan A h t enum j₀ (fun j => chartEnum_onto (gens j) (generates j)) units
      result.1 = code.1 ∧ ∀ j,
        representsFraction v (code.2 j).1 (result.2.val j).val.1 ∧
        ∀ i, representsFraction v ((code.2 j).2 i) ((result.2.val j).val.2 i : S) := by
  exact twistCode_correct test (fun j => chartEnumCode (G j)) (chartFactorCode test H T) j₀
    v hz A h t (fun j => chartEnum (K := K) (R := ↥(A j)) (gens j))
    (fun j => chartEnumCode_correct v (A j) (gens j) (G j) (hg j))
    (chartFactorCode_rep hz hh ht) (fun j => chartEnum_onto (gens j) (generates j)) units
end Q473Plus.Effect.Payload
