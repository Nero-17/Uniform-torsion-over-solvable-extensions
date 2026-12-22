import Q473Plus.Effect.UntwistCode
import Q473Plus.Effect.ChartFactorCode
import Q473Plus.Effect.ChartEnumCode

namespace Q473Plus.Effect.Payload
open Atlas Filter
variable {K J S : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {n l : ℕ} [Fintype J] [Encodable J] [DecidableEq S] [DecidableEq J]

set_option maxHeartbeats 1000000 in
theorem untwistPortal (test : Formula K (Fin n) → Bool) (j₀ : J)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    {m : J → ℕ} (gens : ∀ j, Fin (m j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (G : ∀ j, Fin (m j) → FractionPair K n) (Hc Tc : J → FractionPair K n)
    (hg : ∀ j i, representsFraction v (G j i) (gens j i : S))
    (hH : ∀ j, representsFraction v (Hc j) (h j : S))
    (hT : ∀ j, representsFraction v (Tc j) (t j : S))
    (H : Fin l → S × (∀ j, A j)) (q : Fin l)
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (hn : (H q).1 ≠ 0)
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ y ∈ tupleSpace A h t (b,-1), IsUnit (y.2 j))
    (w : S × (∀ j, A j)) (nz : w.1 ≠ 0)
    (all : ∀ j, ∀ z : A j →ₐ[K] K, z (w.2 j) = 0)
    (grade : ℤ × ℤ) (hw : w ∈ tupleSpace A h t grade) (pos : 0 ≤ grade.2)
    (X W : FractionPair K n × (J → FractionPair K n))
    (hx : representsFraction v X.1 (H q).1 ∧ ∀ j, representsFraction v (X.2 j) ((H q).2 j : S))
    (hc : representsFraction v W.1 w.1 ∧ ∀ j, representsFraction v (W.2 j) (w.2 j : S)) :
    let enum := fun j => chartEnum (K := K) (R := ↥(A j)) (gens j)
    let onto : ∀ j, Function.Surjective (enum j) :=
      fun j => chartEnum_onto (gens j) (generates j)
    let E := fun j => chartEnumCode (G j)
    let F := chartFactorCode test Hc Tc
    ∃ hit : ∃ p, twistCheck test E F j₀ p = true,
      let c := untwistCode test E F j₀ grade X W hit
      let s := eliminateTwist A h t H j₀ q hh hn enum onto units w nz all grade hw pos
      c.1 = s.1 ∧ representsFraction v c.2.1 s.2.val.1 ∧
        ∀ j, representsFraction v (c.2.2 j) (s.2.val.2 j : S) := by
  exact untwistCode_correct test (fun j => chartEnumCode (G j)) (chartFactorCode test Hc Tc)
    j₀ v hz A h t (fun j => chartEnum (K := K) (R := ↥(A j)) (gens j))
    (fun j => chartEnumCode_correct v (A j) (gens j) (G j) (hg j))
    (chartFactorCode_rep hz hH hT) (fun j => chartEnum_onto (gens j) (generates j))
    H q hh hn units w nz all grade hw pos X W hx hc

end Q473Plus.Effect.Payload

