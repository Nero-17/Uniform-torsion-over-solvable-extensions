import Q473Plus.Effect.TargetThresholdBind
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [DecidableEq J] [Encodable J]
    [Encodable K] [NumberField K] [DecidableEq K] {l n r : ℕ}
    (test : Formula K (Fin n) → Bool)
    (X : Fin l → FractionPair K n) (z : FractionPair K n) (Y : J → FractionPair K n)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)

def targetOutput (b a : ℕ) (hit : ∃ p, targetCheck test b a X z Y p = true) : ℕ × ℤ :=
  let p := pairScan (targetCheck test b a X z Y) hit
  (p.1,targetThreshold (a := a) (b := b) (c := p.1) (targetCoeff K J l b a p.1 p.2) M)

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (H : Fin l → S) (s : S) (T : J → S)
    (hx : ∀ i, representsFraction v (X i) (H i)) (hs : representsFraction v z s)
    (hy : ∀ j, representsFraction v (Y j) (T j))

include hz hx hs hy in
theorem targetOutput_correct (b a b' a' : ℕ) (eb : b = b') (ea : a = a')
    (ha : 0 < a) (hn : ∀ i, H i ≠ 0)
    (reg : ∀ i j q, s * (H i * T j ^ a) / H q ^ (b*a) ∈
      Algebra.adjoin K ((fun z => z / H q) '' (Submodule.span K (Set.range H) : Set S))) :
    ∃ hit : ∃ p, targetCheck test b' a' X z Y p = true,
      let sol := targetScan (K := K) (b := b) ha H hn s T reg
      targetOutput test X z Y M b' a' hit =
        (sol.1,targetThreshold (a := a) (b := b) (c := sol.1) sol.2.val M) := by
  subst b' a'
  obtain ⟨hit,hc,hN⟩ := targetThresholdBind test b a X z Y v hz H s T hx hs hy ha hn reg M
  exact ⟨hit,Prod.ext hc.symm hN⟩
end Q473Plus.Effect.Payload

