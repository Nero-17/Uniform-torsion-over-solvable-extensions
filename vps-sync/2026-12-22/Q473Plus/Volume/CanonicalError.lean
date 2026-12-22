import Q473Plus.Volume.StageError

open Filter Topology Module

namespace Q473Plus.Volume

/-- Compare two spaces along their common regular sections. The two
restriction maps need only detect membership in the common subspace. -/
theorem common_section_error {A P B U W : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (i : A →ₗ[ℂ] P) (j : A →ₗ[ℂ] B)
    (u : P →ₗ[ℂ] U) (w : B →ₗ[ℂ] W)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hu : LinearMap.ker u ≤ LinearMap.range i)
    (hw : LinearMap.ker w ≤ LinearMap.range j) :
    |(finrank ℂ P : ℝ) - finrank ℂ B| ≤ max (finrank ℂ U : ℝ) (finrank ℂ W : ℝ) := by
  obtain ⟨p,q⟩ := fixed_member_rank i u hi hu
  obtain ⟨s,t⟩ := fixed_member_rank j w hj hw
  have h₁ : (finrank ℂ P : ℝ) ≤ finrank ℂ B + (finrank ℂ U : ℝ) := by
    exact_mod_cast q.trans (Nat.add_le_add_right s _)
  have h₂ : (finrank ℂ B : ℝ) ≤ finrank ℂ P + (finrank ℂ W : ℝ) := by
    exact_mod_cast t.trans (Nat.add_le_add_right p _)
  apply abs_le.mpr
  constructor
  · linarith only [h₂, le_max_right (finrank ℂ U : ℝ) (finrank ℂ W : ℝ)]
  · linarith only [h₁, le_max_left (finrank ℂ U : ℝ) (finrank ℂ W : ℝ)]

/-- A fixed stage comparison. A common space embeds into the canonical
sections and the comparison sections, with two lower-dimensional defects. -/
theorem canonical_stage_of_common_sections {ι : Type} {r d : ℕ}
    (hd : 0 < d) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (data : ∀ k, Restrictions ι (m k))
    (A B U W : ℕ → Type)
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)] [∀ k, FiniteDimensional ℂ (B k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, FiniteDimensional ℂ (U k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)] [∀ k, FiniteDimensional ℂ (W k)]
    (i : ∀ k, A k →ₗ[ℂ] (data k).P) (j : ∀ k, A k →ₗ[ℂ] B k)
    (u : ∀ k, (data k).P →ₗ[ℂ] U k) (w : ∀ k, B k →ₗ[ℂ] W k)
    (hi : ∀ k, Function.Injective (i k)) (hj : ∀ k, Function.Injective (j k))
    (hu : ∀ k, LinearMap.ker (u k) ≤ LinearMap.range (i k))
    (hw : ∀ k, LinearMap.ker (w k) ≤ LinearMap.range (j k))
    {C : ℝ} (cost : ∀ᶠ k in atTop,
      (finrank ℂ (U k) : ℝ) ≤ C * (m k : ℝ)^r ∧
      (finrank ℂ (W k) : ℝ) ≤ C * (m k : ℝ)^r)
    {v : ℝ} (h : Tendsto (fun k =>
      ((r+1).factorial : ℝ) / (d * (m k : ℝ)^(r+1)) *
        finrank ℂ (B k)) atTop (𝓝 v)) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (d * (m k : ℝ)^(r+1)) *
      finrank ℂ (data k).P) atTop (𝓝 v) := by
  have he : ∀ᶠ k in atTop,
      |(finrank ℂ (data k).P : ℝ) - finrank ℂ (B k)| ≤ C * (m k : ℝ)^r := by
    filter_upwards [cost] with k hk
    exact (common_section_error (i k) (j k) (u k) (w k)
      (hi k) (hj k) (hu k) (hw k)).trans (max_le hk.1 hk.2)
  have ht := (normalized_error_tendsto_zero (r := r) (C := C)
    (E := fun k => (finrank ℂ (data k).P : ℝ) - finrank ℂ (B k)) hm he).div_const (d : ℝ)
  rw [zero_div] at ht
  have hsum := ht.add h
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards with k
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Q473Plus.Volume

