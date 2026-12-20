import HilbertDegree

namespace Q473Plus.Effect.Payload

/-- The component labels are those of the geometric fibre. The degree
formula uses the geometric kernel in characteristic zero. -/
theorem hilbert_components_polar_kernel
    {C : Type} [Fintype C] (identity : C) (coeff : C → ℕ)
    (m : ℕ) (chi : ℕ) (positive : ∀ i, 0 < coeff i) (ample : 0 < chi)
    (total : ∑ i, coeff i = (2 * Atlas.level m) ^ (4 * m))
    (rr : coeff identity = (2 * Atlas.level m) ^ (4 * m) * chi)
    {K : Type} [Fintype K] [One K] (degree : Fintype.card K = chi ^ 2) :
    (∀ i, i = identity) ∧ chi = 1 ∧ ∀ k : K, k = 1 := by
  classical
  have bound : coeff identity ≤ ∑ i, coeff i :=
    Finset.single_le_sum (f := coeff) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have lower : (2 * Atlas.level m) ^ (4 * m) ≤ coeff identity := by
    rw [rr]
    exact Nat.le_mul_of_pos_right _ ample
  have eq := le_antisymm (bound.trans_eq total) lower
  have pos := positive identity
  rw [eq] at pos
  have one : chi = 1 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← rr, eq, mul_one]
  refine ⟨?_, one, ?_⟩
  · intro i
    by_contra ne
    have h : coeff i ≤ ∑ j ∈ Finset.univ.erase identity, coeff j :=
      Finset.single_le_sum (f := coeff) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩)
    have split := Finset.add_sum_erase Finset.univ coeff (Finset.mem_univ identity)
    rw [total, eq] at split
    have := positive i
    omega
  · rw [one, one_pow] at degree
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp degree
    exact fun k => (hx k).trans (hx 1).symm

end Q473Plus.Effect.Payload
