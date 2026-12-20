import Q473Plus.Volume.RelativeLoss

open Filter Topology Module
namespace Q473Plus.Volume

theorem rank_error_of_kernel_restrictions {A B U W : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : A →ₗ[ℂ] B) (u : LinearMap.ker f →ₗ[ℂ] U) (w : B →ₗ[ℂ] W)
    (hu : Function.Injective u) (hw : LinearMap.ker w ≤ LinearMap.range f) :
    |(finrank ℂ B : ℝ) - finrank ℂ A| ≤ max (finrank ℂ U : ℝ) (finrank ℂ W : ℝ) := by
  have ha := f.finrank_range_add_finrank_ker
  have hb := w.finrank_range_add_finrank_ker
  have hx := LinearMap.finrank_le_finrank_of_injective hu
  have hy := Submodule.finrank_mono hw
  have hz := (LinearMap.range w).finrank_le
  have p : (finrank ℂ A : ℝ) ≤ finrank ℂ B + (finrank ℂ U : ℝ) := by
    have := (LinearMap.range f).finrank_le
    exact_mod_cast (show finrank ℂ A ≤ finrank ℂ B + finrank ℂ U by omega)
  have q : (finrank ℂ B : ℝ) ≤ finrank ℂ A + (finrank ℂ W : ℝ) := by
    exact_mod_cast (show finrank ℂ B ≤ finrank ℂ A + finrank ℂ W by omega)
  apply abs_le.mpr
  constructor
  · linarith only [p, le_max_left (finrank ℂ U : ℝ) (finrank ℂ W : ℝ)]
  · linarith only [q, le_max_right (finrank ℂ U : ℝ) (finrank ℂ W : ℝ)]

theorem stage_limit_of_kernel_restrictions {r d : ℕ} (hd : 0 < d)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hp : ∀ k, 0 < m k)
    (A B U W : ℕ → Type)
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)] [∀ k, FiniteDimensional ℂ (B k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, FiniteDimensional ℂ (U k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)] [∀ k, FiniteDimensional ℂ (W k)]
    (f : ∀ k, (Fin d → A k) →ₗ[ℂ] B k)
    (u : ∀ k, LinearMap.ker (f k) →ₗ[ℂ] U k) (w : ∀ k, B k →ₗ[ℂ] W k)
    (hu : ∀ᶠ k in atTop, Function.Injective (u k))
    (hw : ∀ᶠ k in atTop, LinearMap.ker (w k) ≤ LinearMap.range (f k))
    (p q : Polynomial ℝ) (h₁ : p.natDegree ≤ r) (h₂ : q.natDegree ≤ r)
    (hU : ∀ᶠ k in atTop, (finrank ℂ (U k) : ℝ) ≤ p.eval (m k : ℝ))
    (hW : ∀ᶠ k in atTop, (finrank ℂ (W k) : ℝ) ≤ q.eval (m k : ℝ))
    {v : ℝ} (h : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (A k)) atTop (𝓝 v)) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (d * (m k : ℝ)^(r+1)) *
      finrank ℂ (B k)) atTop (𝓝 v) := by
  apply stage_limit_of_rank_error (r := r) hd hm (fun k => finrank ℂ (B k))
    (fun k => (finrank ℂ (A k) : ℝ)) h
  have cmp : ∀ᶠ k in atTop,
      |(finrank ℂ (B k) : ℝ) - ↑(d * finrank ℂ (A k))| ≤
        max (finrank ℂ (U k) : ℝ) (finrank ℂ (W k) : ℝ) := by
    filter_upwards [hu,hw] with k a b
    simpa [Module.finrank_pi_fintype] using
      rank_error_of_kernel_restrictions (f k) (u k) (w k) a b
  simpa only [Nat.cast_mul] using common_hilbert_loss (r := r)
    (a := fun k => d * finrank ℂ (A k)) (b := fun k => finrank ℂ (B k))
    (u := fun k => finrank ℂ (U k)) (w := fun k => finrank ℂ (W k))
    hp cmp p q h₁ h₂ hU hW

end Q473Plus.Volume
