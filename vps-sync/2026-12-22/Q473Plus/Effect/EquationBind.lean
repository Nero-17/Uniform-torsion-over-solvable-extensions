import Q473Plus.Effect.EquationCode
import Q473Plus.Effect.UntwistGeneric
namespace Q473Plus.Effect.Payload
open Atlas Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {l n : ℕ} (test : Formula K (Fin n) → Bool)
    (X : Fin l → FractionPair K n) (q : Fin l)
    [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (hn : (H q).1 ≠ 0) (hx : ∀ i, representsFraction v (X i) (H i).1)

include hz hx in
theorem equationBind {m : ℕ} (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (m,0))
    (nz : s.1 ≠ 0) (all : ∀ j, ∀ u : A j →ₐ[K] K, u (s.2 j) = 0)
    (reg : s.1 / (H q).1 ^ m ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1))
    (d : ℕ) (z : FractionPair K n) (e : d = m) (hc : representsFraction v z s.1) :
    ∃ hit : ∃ p, equationCheck test d X z q p = true,
      let out := projectiveEquation A h t H hh q hn s hs nz all reg
      (⟨out.1,out.2.val⟩ : Σ k : ℕ, (Fin k → Fin l) → K) = equationOutput test d X z q hit := by
  subst d
  exact equationCheck_agrees A h t H hh q hn s hs nz all reg _
    (equationCheck_eq test m X z q v hz (fun i => (H i).1) s.1 hx hc)

include hz hx in
set_option maxHeartbeats 1200000 in
theorem untwistEquation [Fintype J] [Encodable J] [DecidableEq J]
    (G : J → ℕ → FractionPair K n) (F : ℤ × ℤ → J → FractionPair K n)
    (j₀ : J) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))
    (onto : ∀ j, Function.Surjective (enum j))
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ u ∈ tupleSpace A h t (b,-1), IsUnit (u.2 j))
    (w : S × (∀ j, A j)) (nz : w.1 ≠ 0) (all : ∀ j, ∀ u : A j →ₐ[K] K, u (w.2 j) = 0)
    (grade : ℤ × ℤ) (hw : w ∈ tupleSpace A h t grade) (pos : 0 ≤ grade.2)
    (W : FractionPair K n) (hc : representsFraction v W w.1) :
    let s := eliminateTwist A h t H j₀ q hh hn enum onto units w nz all grade hw pos
    ∀ reg : s.2.val.1 / (H q).1 ^ s.1 ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1),
      ∃ hit : ∃ p, twistCheck test G F j₀ p = true,
        let c := untwistGeneric test G F j₀ grade (X q) W hit
        ∃ ok : ∃ p, equationCheck test c.1 X c.2 q p = true,
          let out := projectiveEquation A h t H hh q hn s.2.val s.2.property.1
            s.2.property.2.1 s.2.property.2.2 reg
          (⟨out.1,out.2.val⟩ : Σ k : ℕ, (Fin k → Fin l) → K) = equationOutput test c.1 X c.2 q ok := by
  intro s reg
  obtain ⟨hit,degree,rep⟩ := untwistGeneric_correct test G F j₀ v hz A h t enum hg hf onto
    H q hh hn units w nz all grade hw pos (X q) W (hx q) hc
  exact ⟨hit,equationBind test X q v hz A h t H hh hn hx s.2.val s.2.property.1
    s.2.property.2.1 s.2.property.2.2 reg _ _ degree rep⟩
end Q473Plus.Effect.Payload

