import Mathlib
namespace Q473.CE74.Root808

-- Dirichlet in the residue class -1. No growth parameter occurs in this choice.
theorem primes {ι : Type*} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (dirichlet : ∀ d : ℕ, 1 < d → ∀ B : ℕ, ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ d ∣ p + 1) :
    ∃ p : ι → ℕ, Function.Injective p ∧
      ∀ i, Nat.Prime (p i) ∧ 5 ≤ p i ∧ 2 ^ q i - 1 ∣ p i + 1 := by
  classical
  have aux (s : Finset ι) : ∃ p : ι → ℕ, Set.InjOn p ↑s ∧
      ∀ i ∈ s, Nat.Prime (p i) ∧ 5 ≤ p i ∧ 2 ^ q i - 1 ∣ p i + 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hinj, hp⟩ := ih
      have hpow : 2 ^ 2 ≤ (2 : ℕ) ^ q i := Nat.pow_le_pow_right (by decide) (hq i)
      obtain ⟨l, hl, hb, hd⟩ := dirichlet (2 ^ q i - 1) (by omega) (4 + s.sup p)
      have lt (j) (hj : j ∈ s) : p j < l := by
        have := Finset.le_sup (f := p) hj
        omega
      refine ⟨Function.update p i l, ?_, ?_⟩
      · intro x hx y hy he
        change x ∈ insert i s at hx
        change y ∈ insert i s at hy
        rcases Finset.mem_insert.mp hx with ex | hx <;>
          rcases Finset.mem_insert.mp hy with ey | hy
        · exact ex.trans ey.symm
        · subst x
          have hne : y ≠ i := fun h => hi (h ▸ hy)
          simp [Function.update, hne] at he
          exact False.elim ((lt y hy).ne he.symm)
        · subst y
          have hne : x ≠ i := fun h => hi (h ▸ hx)
          simp [Function.update, hne] at he
          exact False.elim ((lt x hx).ne he)
        · have hx' : x ≠ i := fun h => hi (h ▸ hx)
          have hy' : y ≠ i := fun h => hi (h ▸ hy)
          exact hinj hx hy (by simpa [Function.update, hx', hy'] using he)
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | hj
        · subst j
          simpa using And.intro hl (And.intro (show 5 ≤ l by omega) hd)
        · have hne : j ≠ i := fun h => hi (h ▸ hj)
          simpa [Function.update, hne] using hp j hj
  obtain ⟨p, hi, hp⟩ := aux Finset.univ
  exact ⟨p, fun _ _ h => hi (Finset.mem_univ _) (Finset.mem_univ _) h,
    fun i => hp i (Finset.mem_univ i)⟩

-- Choose the residue root from a cyclic generator of the quadratic residue field.
theorem residue_root {k : Type*} [Field k] (p d : ℕ) (hp : 5 ≤ p)
    (hd : d ∣ p + 1) (z : kˣ) (hz : orderOf z = p ^ 2 - 1) :
    ∃ t : kˣ, orderOf t = d := by
  obtain ⟨m, hm⟩ := hd
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hm; omega)
  let n := m * (p - 1)
  have hn : 0 < n := Nat.mul_pos hmpos (by omega)
  have he : orderOf z = n * d := by
    rw [hz]
    have e : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have e' : (p + 1) * (p - 1) + 1 = p ^ 2 := by
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        rw [hb, Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
      omega
    rw [e, hm]
    dsimp [n]
    ring
  refine ⟨z ^ n, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_⟩
  · rw [← pow_mul, ← he, pow_orderOf_eq_one]
  · have h := pow_orderOf_eq_one (z ^ n)
    rw [← pow_mul] at h
    have hdiv := orderOf_dvd_of_pow_eq_one h
    rw [he] at hdiv
    exact (Nat.mul_dvd_mul_iff_left hn).mp hdiv

variable {O : Type*} [CommRing O]

private theorem unit_sum (x : O) (d : ℕ) (ho : Odd d) (hx : x ^ d = 1)
    (h2 : IsUnit (2 : O)) : IsUnit (1 + x) := by
  have h : (1 + x) * (∑ i ∈ Finset.range d, (-x) ^ i) = (2 : O) := by
    have e := geom_sum_mul (-x) d
    rw [ho.neg_pow, hx] at e
    linear_combination -e
  exact isUnit_of_mul_isUnit_left (h.symm ▸ h2 : IsUnit ((1 + x) * (∑ i ∈ Finset.range d, (-x) ^ i)))

-- A multiplicative residue lift commuting with Frobenius in the unramified ring.
theorem lift_root {k : Type*} [Field k] (lift : kˣ →* Oˣ)
    (red : Oˣ →* kˣ) (section_lift : ∀ t, red (lift t) = t)
    (σ : O →+* O) (p q a : ℕ) (hq : 2 ≤ q)
    (hp : 2 ^ q - 1 ∣ p + 1) (h2 : IsUnit (2 : O))
    (frob : ∀ t, σ (lift t : O) = (lift t : O) ^ p)
    (t : kˣ) (ht : orderOf t = 2 ^ q - 1) :
    ∃ u : Oˣ, red u = t ∧ orderOf u = 2 ^ q - 1 ∧ σ (u : O) = (↑(u⁻¹) : O) ∧
      ∃ v : Oˣ, (v : O) = 1 + (↑(u⁻¹) : O) ^ (2 ^ a) ∧
        σ (v : O) * (↑(v⁻¹) : O) = (u : O) ^ (2 ^ a) := by
  let u := lift t
  have hu : u ^ (2 ^ q - 1) = 1 := by
    rw [← ht]
    exact (map_pow lift t _).symm.trans (by rw [pow_orderOf_eq_one, map_one])
  have hord : orderOf u = 2 ^ q - 1 := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hu)
    rw [← ht]
    apply orderOf_dvd_of_pow_eq_one
    calc
      t ^ orderOf u = red (u ^ orderOf u) := by rw [map_pow, show red u = t from section_lift t]
      _ = 1 := by rw [pow_orderOf_eq_one, map_one]
  have hpow : u ^ p = u⁻¹ := by
    suffices he : u ^ p * u = 1 from by
      calc
        _ = u ^ p * u * u⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [he, one_mul]
    rw [← pow_succ]
    obtain ⟨c, hc⟩ := hp
    rw [hc, pow_mul, hu, one_pow]
  have hs : σ (u : O) = (↑(u⁻¹) : O) := by
    rw [show σ (u : O) = (u : O) ^ p from frob t, ← Units.val_pow_eq_pow_val, hpow]
  have hsi : σ (↑(u⁻¹) : O) = (u : O) := by
    have h : σ (↑(u⁻¹) : O) * (↑(u⁻¹) : O) = 1 := by
      have hmap : σ (↑(u⁻¹) : O) * σ (u : O) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [hs] at hmap
      exact hmap
    calc
      _ = σ (↑(u⁻¹) : O) * (↑(u⁻¹) : O) * (u : O) := by rw [mul_assoc, Units.inv_mul, mul_one]
      _ = _ := by rw [h, one_mul]
  have ho : Odd (2 ^ q - 1) := by
    refine ⟨2 ^ (q - 1) - 1, ?_⟩
    have e : (2 : ℕ) ^ q = 2 ^ (q - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have : 0 < (2 : ℕ) ^ (q - 1) := by positivity
    omega
  have hx : ((↑(u⁻¹) : O) ^ (2 ^ a)) ^ (2 ^ q - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, inv_pow, hu, inv_one]
    simp
  obtain ⟨v, hv⟩ := unit_sum _ _ ho hx h2
  refine ⟨u, section_lift t, hord, hs, v, hv, ?_⟩
  have he : σ (v : O) = (u : O) ^ (2 ^ a) * (v : O) := by
    rw [hv, map_add, map_one, map_pow, hsi, mul_add, mul_one, ← mul_pow, Units.mul_inv, one_pow, add_comm]
  rw [he, mul_assoc, Units.mul_inv, mul_one]

end Q473.CE74.Root808
