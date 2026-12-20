import Mathlib

namespace Q473Plus.Cad

variable {ι : Type} [Fintype ι]
local notation "L" => ι → ℤ

/-- Divide the whole orbit of the first difference by three. -/
private theorem orbit_mod3_fixed (T : (L) ≃ₗ[ℤ] (L))
    (ker : ∀ x, ∃ y, T x - x = (3 : ℤ) • y)
    (p : ℕ) (hp : 0 < p) (period : T ^ p = 1)
    (B : ℕ) (x : L) (bound : ∀ n : ℕ, ∀ i, (((T ^ n) x) i).natAbs ≤ B) :
    T x = x := by
  induction B using Nat.strong_induction_on generalizing x with
  | ind B ih =>
    by_cases hB : B = 0
    · have hx : x = 0 := by
        ext i
        simpa [hB] using bound 0 i
      rw [hx, map_zero]
    obtain ⟨y, hy⟩ := ker x
    have ty : T y = y := by
      apply ih (B-1) (by omega) y
      intro n i
      have eq := congrArg (fun z : L => z i) (congrArg (fun z : L => (T ^ n) z) hy)
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at eq
      have a := bound (n+1) i
      rw [pow_succ] at a
      change (((T ^ n) (T x)) i).natAbs ≤ B at a
      have b := bound n i
      omega
    have orbit : ∀ n : ℕ, (T ^ n) x = x + (n : ℤ) • (T x - x) := by
      intro n
      induction n with
      | zero => simp
      | succ n hn =>
        rw [pow_succ']
        change T ((T ^ n) x) = _
        rw [hn, map_add, map_smul, hy, map_smul, ty, Nat.cast_succ, add_smul, one_smul]
        rw [← hy]
        abel
    have eq := orbit p
    rw [period] at eq
    change x = x + (p : ℤ) • (T x - x) at eq
    have hz : (p : ℤ) • (T x - x) = 0 := by
      exact add_left_cancel (eq.symm.trans (add_zero x).symm)
    ext i
    have hi := congrArg (fun z : L => z i) hz
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (by positivity))

theorem mod3_integral_torsion_free (T : (L) ≃ₗ[ℤ] (L))
    (ker : ∀ x, ∃ y, T x - x = (3 : ℤ) • y)
    (p : ℕ) (hp : 0 < p) (period : T ^ p = 1) : T = 1 := by
  classical
  apply LinearEquiv.ext
  intro x
  let b : ℕ → ℕ := fun n => Finset.univ.sup fun i => (((T ^ n) x) i).natAbs
  apply orbit_mod3_fixed T ker p hp period ((Finset.range p).sup b) x
  intro n i
  have e : T ^ n = T ^ (n % p) := by
    calc
      T ^ n = T ^ (n % p + p * (n / p)) := congrArg (fun k : ℕ => T ^ k) (Nat.mod_add_div n p).symm
      _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [e]
  exact le_trans (show (((T ^ (n % p)) x) i).natAbs ≤ b (n % p) from
    Finset.le_sup (f := fun j => (((T ^ (n % p)) x) j).natAbs) (Finset.mem_univ i))
    (Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.mod_lt n hp)))

theorem mod3_finite_ray_order {G : Type} [Group G]
    (red : ((L) ≃ₗ[ℤ] (L)) →* G)
    (ker : ∀ T, red T = 1 → ∀ x, ∃ y, T x - x = (3 : ℤ) • y)
    (T : (L) ≃ₗ[ℤ] (L)) (fin : orderOf T ≠ 0) :
    orderOf (red T) = orderOf T := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  · apply orderOf_dvd_of_pow_eq_one
    apply mod3_integral_torsion_free _ (ker _ (by rw [map_pow, pow_orderOf_eq_one]))
      (orderOf T) (Nat.pos_of_ne_zero fin)
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

end Q473Plus.Cad

