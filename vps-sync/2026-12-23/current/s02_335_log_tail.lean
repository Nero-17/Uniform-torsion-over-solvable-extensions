import Mathlib

namespace Q473.LogTail335
open Filter Topology

variable (p : ℕ) [Fact p.Prime]

private theorem coeff (n : ℕ) :
    ∃ d : ℤ_[p], ((n + 2 : ℕ) : ℤ_[p]) * d = (-1 : ℤ_[p]) ^ (n+1) * p ^ (n+1) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨e, m, hm, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n + 2 ≠ 0 by omega) p hp.ne_one
  have he : e ≤ n + 1 := by
    have hl : e + 1 ≤ p ^ e := by
      clear eq
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ]
        have := Nat.mul_le_mul ih hp.two_le
        omega
    have hu := Nat.le_of_dvd (by omega : 0 < n + 2) (show p ^ e ∣ n + 2 from ⟨m, eq⟩)
    omega
  have unit : IsUnit (m : ℤ_[p]) := by
    have hz : PadicInt.toZMod (m : ℤ_[p]) ≠ 0 := by
      rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact hm
    rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod] at hz
    exact not_not.mp (show ¬ ¬ IsUnit (m : ℤ_[p]) from hz)
  obtain ⟨u, hu⟩ := unit
  refine ⟨↑(u⁻¹) * (-1 : ℤ_[p]) ^ (n+1) * p ^ (n+1-e), ?_⟩
  rw [eq, Nat.cast_mul, Nat.cast_pow, ← hu]
  calc
    _ = (-1 : ℤ_[p]) ^ (n+1) * ((p : ℤ_[p]) ^ e * p ^ (n+1-e)) *
        (↑u * (↑(u⁻¹) : ℤ_[p])) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le he, Units.mul_inv, mul_one]

theorem tail {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℤ_[p]) :
    ∃ (a : ℕ → Matrix ι ι ℤ_[p]) (T : Matrix ι ι ℤ_[p]), HasSum a T ∧
      ∀ n, (a n).map (algebraMap ℤ_[p] ℚ_[p]) =
        ((-1 : ℚ_[p]) ^ (n+1) / ((n + 2 : ℕ) : ℚ_[p])) •
          (((p : ℚ_[p]) ^ 2) • Y.map (algebraMap ℤ_[p] ℚ_[p])) ^ (n+1) ∧
        ∃ Z : Matrix ι ι ℤ_[p], a n = (p : ℤ_[p]) • Z := by
  choose d hd using coeff p
  let a := fun n : ℕ => ((p : ℤ_[p]) ^ (n+1) * d n) • Y ^ (n+1)
  have hs (i j : ι) : Summable (fun n => a n i j) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, fun n hn => ?_⟩
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ hk
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    change (p : ℤ_[p]) ^ k ∣ ((p : ℤ_[p]) ^ (n+1) * d n) * (Y ^ (n+1)) i j
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  refine ⟨a, Matrix.of (fun i j => ∑' n, a n i j), ?_, ?_⟩
  · exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => (hs i j).hasSum
  intro n
  constructor
  · let f := algebraMap ℤ_[p] ℚ_[p]
    have hc := congrArg f (hd n)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one] at hc
    have hne : ((n + 2 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    dsimp only [a]
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_pow, smul_pow, smul_smul]
    congr 1
    change f _ = _
    rw [map_mul, map_pow, map_natCast, div_mul_eq_mul_div, eq_div_iff hne]
    calc
      _ = (p : ℚ_[p]) ^ (n+1) * (((n + 2 : ℕ) : ℚ_[p]) * f (d n)) := by ring
      _ = _ := by rw [hc, ← pow_mul, mul_comm 2 (n+1), pow_mul]; ring
  · refine ⟨((p : ℤ_[p]) ^ n * d n) • Y ^ (n+1), ?_⟩
    dsimp only [a]
    rw [pow_succ' (p : ℤ_[p]), mul_assoc, smul_smul]

end Q473.LogTail335
