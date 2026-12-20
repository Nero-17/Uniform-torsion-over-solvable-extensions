import Q473Plus.Primary

namespace Q473Plus.TowerTorsion9

variable {A : Type*} [AddCommGroup A]

theorem exact_component (x : A) (hx : 0 < addOrderOf x)
    (m : ℕ) (hm : m ∣ addOrderOf x) :
    ∃ y : A, addOrderOf y = m := by
  obtain ⟨q, hq⟩ := hm
  have hpos : 0 < q := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hq
    exact (Nat.ne_of_gt hx) hq)
  refine ⟨q • x, Nat.dvd_antisymm ?_ ?_⟩
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← mul_smul, ← hq, addOrderOf_nsmul_eq_zero]
  · have h := addOrderOf_nsmul_eq_zero (q • x)
    rw [← mul_smul] at h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hq] at hd
    exact (mul_dvd_mul_iff_right hpos.ne').mp hd

theorem uniform_kill (s : Finset ℕ) (e : ℕ → ℕ)
    (support : ∀ p : ℕ, p.Prime → ∀ y : A, addOrderOf y = p → p ∈ s)
    (depth : ∀ p ∈ s, Nat.Prime p → ∀ k : ℕ, ∀ y : A, addOrderOf y = p^k → k ≤ e p)
    (x : A) (hx : 0 < addOrderOf x) :
    (∏ p ∈ s, p ^ e p) • x = 0 := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  have sub : (addOrderOf x).primeFactors ⊆ s := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨y, hy⟩ := exact_component x hx p hd
    exact support p hprime y hy
  have fac : (∏ p ∈ (addOrderOf x).primeFactors, p ^ (addOrderOf x).factorization p) =
      addOrderOf x := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hx.ne'
  refine dvd_trans (dvd_of_eq fac.symm) ?_
  refine dvd_trans (b := ∏ p ∈ (addOrderOf x).primeFactors, p ^ e p) ?_ ?_
  swap
  · skip
    apply Finset.prod_dvd_prod_of_subset
    exact sub
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hd : p ^ (addOrderOf x).factorization p ∣ addOrderOf x := by
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ (addOrderOf x).factorization q) hp)
      (dvd_of_eq fac)
  obtain ⟨y, hy⟩ := exact_component x hx _ hd
  exact pow_dvd_pow p (depth p (sub hp) (Nat.mem_primeFactors.mp hp).1 _ y hy)

theorem count (s : Finset ℕ) (e : ℕ → ℕ) (g : ℕ)
    (tors : ∀ x : A, 0 < addOrderOf x)
    (support : ∀ p : ℕ, p.Prime → ∀ y : A, addOrderOf y = p → p ∈ s)
    (depth : ∀ p ∈ s, Nat.Prime p → ∀ k : ℕ, ∀ y : A, addOrderOf y = p^k → k ≤ e p)
    (kernel : ∀ n : ℕ, 0 < n → (∀ x : A, n • x = 0) → Finite A ∧ Nat.card A ≤ n^(2*g))
    (primes : ∀ p ∈ s, Nat.Prime p) :
    Finite A ∧ Nat.card A ≤ ∏ p ∈ s, p^(2*g*e p) := by
  have h := kernel (∏ p ∈ s, p ^ e p)
    (Finset.prod_pos fun p hp => pow_pos (primes p hp).pos _)
    (fun x => uniform_kill s e support depth x (tors x))
  rw [← Finset.prod_pow] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, Nat.mul_comm (e p)]

end Q473Plus.TowerTorsion9
