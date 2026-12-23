import Mathlib
namespace Q473.CE74.S102492B
private theorem clearDen (q : ℚ) (m : ℕ) (h : q.den ∣ m) :
    ∃ z : ℤ, (m : ℚ) * q = (z : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hq : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)
  push_cast
  rw [hq]
  ring
theorem simultaneous_cartier {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] (primes finiteOrder : Finset ι) (order : ι → ℕ+)
    (base : ι → ℚ) (prime : ι → V) (cartier : AddSubgroup V)
    (hprime : ∀ i ∈ primes, prime i ∈ cartier) (hsub : finiteOrder ⊆ primes) :
    ∃ m : ℕ, 0 < m ∧
      ((m : ℚ) • (∑ i ∈ primes, base i • prime i)) ∈ cartier ∧
      (∀ i ∈ finiteOrder, ((m : ℚ) • (((order i : ℕ) : ℚ)⁻¹ • prime i)) ∈ cartier) ∧
      ((m : ℚ) • ((∑ i ∈ primes, base i • prime i) -
        ∑ i ∈ finiteOrder, ((order i : ℕ) : ℚ)⁻¹ • prime i)) ∈ cartier := by
  let m := (∏ i ∈ primes, (base i).den) * ∏ i ∈ finiteOrder, (((order i : ℕ) : ℚ)⁻¹).den
  have term (i : ι) (hi : i ∈ primes) (q : ℚ) (hd : q.den ∣ m) :
      (m : ℚ) • (q • prime i) ∈ cartier := by
    obtain ⟨z, hz⟩ := clearDen q m hd
    rw [smul_smul, hz, Int.cast_smul_eq_zsmul]
    exact cartier.zsmul_mem (hprime i hi) z
  have hb : (m : ℚ) • (∑ i ∈ primes, base i • prime i) ∈ cartier := by
    rw [Finset.smul_sum]
    apply cartier.sum_mem
    intro i hi
    exact term i hi _ (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (base j).den) hi) _)
  have hf (i : ι) (hi : i ∈ finiteOrder) :
      (m : ℚ) • (((order i : ℕ) : ℚ)⁻¹ • prime i) ∈ cartier :=
    term i (hsub hi) _ (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => (((order j : ℕ) : ℚ)⁻¹).den) hi) _)
  refine ⟨m, Nat.mul_pos (Finset.prod_pos fun i _ => (base i).den_pos)
    (Finset.prod_pos fun i _ => (((order i : ℕ) : ℚ)⁻¹).den_pos), hb, hf, ?_⟩
  rw [smul_sub]
  apply cartier.sub_mem hb
  rw [Finset.smul_sum]
  exact cartier.sum_mem hf
end Q473.CE74.S102492B