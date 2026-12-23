import Mathlib

open Filter Topology
namespace Q473Plus.Exact.Phase426

variable {ι : Type*} (s : Finset ι) (b c : ι → ℝ)

noncomputable def coeff (x : ℝ) : ℝ :=
  ∑ i ∈ s, if b i = x then c i else 0

theorem dominant (hb : ∀ i ∈ s, 0 < b i)
    (hn : ∃ n : ℕ, (∑ i ∈ s, c i * b i ^ n) ≠ 0) :
    ∃ x ∈ s.image b, coeff s b c x ≠ 0 ∧
      Tendsto (fun n : ℕ => (∑ i ∈ s, c i * b i ^ n) / x ^ n)
        atTop (𝓝 (coeff s b c x)) := by
  classical
  let t := (s.image b).filter fun x => coeff s b c x ≠ 0
  have regroup (n : ℕ) :
      (∑ i ∈ s, c i * b i ^ n) = ∑ y ∈ t, coeff s b c y * y ^ n := by
    calc
      _ = ∑ y ∈ s.image b, coeff s b c y * y ^ n := by
        simp only [coeff, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        simp [ite_mul, Finset.mem_image_of_mem b hi]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro y hy h
        have hz : coeff s b c y = 0 := by
          by_contra hne
          exact h (Finset.mem_filter.mpr ⟨hy, hne⟩)
        rw [hz, zero_mul]
  have ht : t.Nonempty := by
    by_contra he
    obtain ⟨n, hn'⟩ := hn
    exact hn' (by rw [regroup, Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty])
  obtain ⟨x, hx, hmax⟩ := t.exists_max_image id ht
  have pos (y : ℝ) (hy : y ∈ t) : 0 < y := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    exact hb i hi
  refine ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, ?_⟩
  have lim : Tendsto (fun n : ℕ => ∑ y ∈ t, coeff s b c y * (y / x) ^ n)
      atTop (𝓝 (∑ y ∈ t, if y = x then coeff s b c y else 0)) := by
    have sum_limit (a : Finset ℝ) (f : ℝ → ℕ → ℝ) (g : ℝ → ℝ)
        (h : ∀ y ∈ a, Tendsto (f y) atTop (𝓝 (g y))) :
        Tendsto (fun n => ∑ y ∈ a, f y n) atTop (𝓝 (∑ y ∈ a, g y)) := by
      induction a using Finset.induction_on with
      | empty => simp
      | @insert z a hz ih =>
        simp only [Finset.sum_insert hz]
        exact (h z (Finset.mem_insert_self z a)).add
          (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine sum_limit t (fun y n => coeff s b c y * (y / x) ^ n)
      (fun y => if y = x then coeff s b c y else 0) ?_
    intro y hy
    by_cases h : y = x
    · subst y
      simpa [div_self (ne_of_gt (pos x hx))] using
        (show Tendsto (fun _ : ℕ => coeff s b c x) atTop (𝓝 (coeff s b c x)) from tendsto_const_nhds)
    · have lt : y < x := lt_of_le_of_ne (hmax y hy) h
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (pos y hy).le (pos x hx).le) ((div_lt_one (pos x hx)).mpr lt)
      simpa [h] using hp.const_mul (coeff s b c y)
  simpa only [regroup, Finset.sum_div, div_pow, mul_div_assoc,
    Finset.sum_ite_eq', if_pos hx] using lim

end Q473Plus.Exact.Phase426
