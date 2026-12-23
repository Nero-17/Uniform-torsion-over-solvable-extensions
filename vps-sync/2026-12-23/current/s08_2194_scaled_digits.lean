import s08_2199_repr

open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {I M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

theorem scaled_digits_2194 (u : I → M) (c : ℕ) (x : M)
    (hx : x ∈ (p : ℤ_[p]) ^ c • Submodule.span ℤ_[p] (Set.range u)) :
    ∃ (s : Finset I) (n : I → ℕ) (y : M),
      y ∈ (p : ℤ_[p]) ^ c • Submodule.span ℤ_[p] (Set.range u) ∧
      (∀ i ∈ s, n i < p) ∧
      ∀ a : ℕ, (p : ℤ_[p]) ^ a • x =
        (∑ i ∈ s, n i • ((p : ℤ_[p]) ^ a • ((p : ℤ_[p]) ^ c • u i))) +
          (p : ℤ_[p]) ^ (a+1) • y := by
  classical
  obtain ⟨v,hv,rfl⟩ := hx
  have hmem : v ∈ LinearMap.range (Finsupp.linearCombination ℤ_[p] u) := by
    rw [Finsupp.range_linearCombination]
    exact hv
  obtain ⟨f,hf⟩ := hmem
  have he : (∑ i ∈ f.support, f i • u i) = v := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hf
  choose n hn hex using fun i => bounded_repr_2199 (f i)
  choose t ht using hex
  let w := ∑ i ∈ f.support, t i • u i
  have hw : w ∈ Submodule.span ℤ_[p] (Set.range u) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨f.support, n, (p : ℤ_[p]) ^ c • w, ⟨w,hw,rfl⟩, fun i _ => hn i, ?_⟩
  intro a
  change (p : ℤ_[p]) ^ a • ((p : ℤ_[p]) ^ c • v) = _
  rw [← he]
  unfold w
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht i, add_smul, smul_add, smul_add]
  congr 1
  · rw [Nat.cast_smul_eq_nsmul, smul_comm ((p : ℤ_[p]) ^ c) (n i),
      smul_comm ((p : ℤ_[p]) ^ a) (n i)]
  · simp only [smul_smul, pow_succ]
    congr 1
    ring

#print axioms scaled_digits_2194
