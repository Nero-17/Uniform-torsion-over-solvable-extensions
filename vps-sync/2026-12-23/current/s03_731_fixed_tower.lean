import Q473Plus.Surface.ActualPeriod

namespace Q473Plus.Surface.FixedTower731
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact

def positivePeriod (p r s : ℕ) (count : ℕ → ℕ) : Prop :=
  ∀ h : ℕ, 0 < h →
    (Nat.log p (count (h+s)) : ℤ) - (4:ℤ)*r*2^(h+s) =
    (Nat.log p (count h) : ℤ) - (4:ℤ)*r*2^h

def leastPeriods (p r : ℕ) (count : ℕ → ℕ) (n : ℕ) : Prop :=
  IsLeast {s : ℕ | 0 < s ∧ positivePeriod p r s count} n ∧
  IsLeast {s : ℕ | 0 < s ∧ periodOfError p r s count} n

theorem fixed_tower {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [NumberField ↥E] (B : PullbackModel A (baseSpecMap E))
    {p r L : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hL : 2 ≤ L) (hr : 7*L ≤ 4*r)
    (hc : ∀ h : ℕ, 0 < h → Nat.card (PrimaryTower B.variety p h) =
      p^(4*r*2^h-7*L+1+correction p L h)) :
    leastPeriods p r (fun h => Nat.card (PrimaryTower B.variety p h))
      (orderOf (2 : ZMod (p^(L-1)))) ∧
    (p = 5 → leastPeriods p r (fun h => Nat.card (PrimaryTower B.variety p h))
      (4 * 5^(L-2))) := by
  let count := fun h => Nat.card (PrimaryTower B.variety p h)
  let n := orderOf (2 : ZMod (p^(L-1)))
  have prime : p.Prime := Fact.out
  have hn : 0 < n := by
    have cop : Nat.Coprime 2 (p^(L-1)) :=
      (prime.odd_of_ne_two (by omega)).coprime_two_left.pow_right _
    haveI : NeZero (p^(L-1)) := ⟨pow_ne_zero _ prime.ne_zero⟩
    have t := orderOf_pos (ZMod.unitOfCoprime 2 cop)
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at t
    exact t
  have eq (h : ℕ) (hh : 0 < h) :
      (Nat.log p (count h) : ℤ) - (4:ℤ)*r*2^h = 1 - (7:ℤ)*L + correction p L h := by
    have le := hr.trans (Nat.le_mul_of_pos_right (4*r) (show 0 < 2^h by positivity))
    unfold count
    rw [hc h hh, Nat.log_pow (by omega : 1 < p), Nat.cast_add, Nat.cast_add, Nat.cast_sub le]
    push_cast
    ring
  have pos : positivePeriod p r n count := by
    intro h hh
    rw [eq (h+n) (by omega), eq h hh,
      correction_period (s := n) prime.ne_one hh L (dvd_refl _)]
  have lower (s : ℕ) (hs : 0 < s) (he : periodOfError p r s count) : n ≤ s :=
    Nat.le_of_dvd hs ((period_of_counts hp hr count hc s).mp he)
  have both : leastPeriods p r count n := by
    refine ⟨⟨⟨hn, pos⟩, ?_⟩, ⟨⟨hn, 1, pos⟩, ?_⟩⟩
    · intro s hs
      exact lower s hs.1 ⟨1, hs.2⟩
    · intro s hs
      exact lower s hs.1 hs.2
  refine ⟨both, fun h5 => ?_⟩
  have en : n = 4 * 5^(L-2) := by
    unfold n
    rw [h5, show L-1 = L-2+1 by omega, order_five_power]
  exact en ▸ both

end Q473Plus.Surface.FixedTower731
#print axioms Q473Plus.Surface.FixedTower731.fixed_tower
