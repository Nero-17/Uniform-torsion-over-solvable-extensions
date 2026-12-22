import Q473Plus.Effect.TargetCode
import Q473Plus.Effect.TargetThreshold
namespace Q473Plus.Effect.Payload
open Atlas
open FractionPair
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [DecidableEq J] [Encodable J]
  [Encodable K] {l n : ℕ} (test : Formula K (Fin n) → Bool)
  (b a : ℕ) (X : Fin l → FractionPair K n) (z : FractionPair K n) (Y : J → FractionPair K n)

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (H : Fin l → S) (s : S) (T : J → S)
  (hx : ∀ i, representsFraction v (X i) (H i)) (hs : representsFraction v z s)
  (hy : ∀ j, representsFraction v (Y j) (T j))

include hz hx hs hy in
theorem targetThresholdBind [NumberField K] [DecidableEq K] (ha : 0 < a)
    (hn : ∀ i, H i ≠ 0)
    (reg : ∀ i j q, s * (H i * T j ^ a) / H q ^ (b*a) ∈
      Algebra.adjoin K ((fun z => z / H q) '' (Submodule.span K (Set.range H) : Set S)))
    {r : ℕ} (M : Fin r → Matrix (Fin r) (Fin r) ℤ) :
    ∃ hit : ∃ p, targetCheck test b a X z Y p = true,
      let p := pairScan (targetCheck test b a X z Y) hit
      (targetScan ha H hn s T reg).1 = p.1 ∧
      targetThreshold (b := b) (c := p.1) (targetCoeff K J l b a p.1 p.2) M =
      targetThreshold (b := b) (c := (targetScan ha H hn s T reg).1)
        (targetScan ha H hn s T reg).2.val M := by
  obtain ⟨hit,hc,hu⟩ := targetCheck_agrees ha H hn s T reg _
    (targetCheck_eq test b a X z Y v hz H s T hx hs hy)
  refine ⟨hit,hc,?_⟩
  have aux (c d : ℕ) (U : Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K)
      (V : Fin l × (J × Fin l) → (Fin a → Fin (b+d) → Fin l) → K)
      (e : c = d) (f : HEq U V) :
      targetThreshold (b := b) (c := d) V M = targetThreshold (b := b) (c := c) U M := by
    subst d
    rw [eq_of_heq f]
  exact aux _ _ _ _ hc hu
end Q473Plus.Effect.Payload

