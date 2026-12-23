import Mathlib

namespace Q473.CE74.QuotTorsion

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (f : X →+ Y) [Finite f.ker] (ℓ : ℕ)

lemma bez {A : Type*} [AddCommGroup A] (a m : ℕ) (hc : a.Coprime m)
    (x : A) (hx : a • x = 0) : x = Nat.gcdB a m • (m • x) := by
  have hb := Nat.gcd_eq_gcd_ab a m
  rw [hc.gcd_eq_one, Nat.cast_one] at hb
  have h := congrArg (fun z : ℤ => z • x) hb
  change (1 : ℤ) • x = _ at h
  rw [one_smul, add_smul, mul_comm (a : ℤ), mul_comm (m : ℤ),
    mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hx, smul_zero, zero_add] at h
  exact h

theorem s07_1930_quot_torsion (hf : Function.Surjective f)
    (hc : ℓ.Coprime (Nat.card f.ker)) :
    (∀ n : ℕ, ∀ y : Y, ℓ^n • y = 0 → ∃! x : X, f x = y ∧ ℓ^n • x = 0) ∧
    (∀ y : ℕ → Y, (∀ n, ℓ^n • y n = 0) → (∀ n, ℓ • y (n+1) = y n) →
      ∃ x : ℕ → X, (∀ n, f (x n) = y n ∧ ℓ^n • x n = 0) ∧
        ∀ n, ℓ • x (n+1) = x n) := by
  let m := Nat.card f.ker
  have kill (x : X) (hx : f x = 0) : m • x = 0 := by
    exact congrArg Subtype.val
      (show Nat.card f.ker • (⟨x, hx⟩ : f.ker) = 0 from card_nsmul_eq_zero')
  have lift (n : ℕ) (y : Y) (hy : ℓ^n • y = 0) :
      ∃! x : X, f x = y ∧ ℓ^n • x = 0 := by
    obtain ⟨z, hz⟩ := hf y
    have cp : (ℓ^n).Coprime m := hc.pow_left n
    refine ⟨Nat.gcdB (ℓ^n) m • (m • z), ⟨?_, ?_⟩, ?_⟩
    · rw [map_zsmul, map_nsmul, hz]
      exact (bez _ _ cp y hy).symm
    · have hk := kill (ℓ^n • z) (by rw [map_nsmul, hz, hy])
      rw [smul_comm (ℓ^n) (Nat.gcdB _ _), smul_comm (ℓ^n) m, hk, smul_zero]
    · rintro w ⟨hw, ht⟩
      have hk := kill (w-z) (by rw [map_sub, hw, hz, sub_self])
      rw [smul_sub, sub_eq_zero] at hk
      exact (bez _ _ cp w ht).trans (congrArg (fun t : X => Nat.gcdB (ℓ^n) m • t) hk)
  refine ⟨lift, ?_⟩
  intro y ht hy
  choose x hx using fun n => (lift n (y n) (ht n)).exists
  refine ⟨x, hx, ?_⟩
  intro n
  apply (lift n (y n) (ht n)).unique _ (hx n)
  constructor
  · rw [map_nsmul, (hx (n+1)).1, hy]
  · rw [← mul_smul, ← pow_succ]
    exact (hx (n+1)).2

end Q473.CE74.QuotTorsion
