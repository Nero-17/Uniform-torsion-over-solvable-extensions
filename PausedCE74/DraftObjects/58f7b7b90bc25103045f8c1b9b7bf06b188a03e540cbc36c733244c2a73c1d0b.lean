import Main10Next

namespace Q473Plus.Surface

/-- Projection in the integral basis (1,ω), after dividing by the unit u^N v. -/
def omegaProjection (n : ℕ) : ℤ × ℤ →+ ZMod n where
  toFun x := x.2
  map_zero' := by simp
  map_add' := by intro x y; simp

theorem omegaProjection_kernel (n : ℕ) (x : ℤ × ℤ) :
    x ∈ (omegaProjection n).ker ↔ (n : ℤ) ∣ x.2 := by
  change (x.2 : ZMod n) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem omegaProjection_index (n : ℕ) [NeZero n] :
    Nat.card ((ℤ × ℤ) ⧸ (omegaProjection n).ker) = n := by
  have surj : Function.Surjective (omegaProjection n) := by
    intro y
    refine ⟨(0, (y.val : ℤ)), ?_⟩
    change ((y.val : ℤ) : ZMod n) = y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (omegaProjection n) surj).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- The two normalized coordinate quotients before rescaling and subtracting
the index of P. The second coordinate has no ω generator on fixed layers. -/
theorem simultaneous_normalized_index {G : Type*} [CommGroup G] [DecidableEq G]
    (σ : G ≃* G) (u : G) (inv : σ u = u⁻¹)
    (q : ℕ) (hq : 2 ≤ q) (ord : orderOf u = 2 ^ q - 1)
    (p : ℕ) [NeZero p] (h a L : ℕ) :
    Nat.card (((ℤ × ℤ) ⧸ (omegaProjection (p ^ L)).ker) ×
      ((ℤ × ℤ) ⧸ (omegaProjection (p ^
        (if σ (u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ)) =
          u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ) then 2 * L else L))).ker)) =
      p ^ (2 * L + (if h % q = a % q then L else 0)) := by
  rw [Nat.card_prod, omegaProjection_index, omegaProjection_index, ← pow_add]
  simp only [simultaneous_fixed_multiplier σ u inv q hq ord h a]
  congr 1
  split <;> omega

end Q473Plus.Surface
