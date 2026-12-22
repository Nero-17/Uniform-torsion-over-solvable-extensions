import Mathlib

open Module

namespace Q473Plus.Volume

theorem rank_error_of_embeddings {d : ℕ}
    {lower upper pull sections : Type}
    [AddCommGroup lower] [Module ℂ lower] [FiniteDimensional ℂ lower]
    [AddCommGroup upper] [Module ℂ upper] [FiniteDimensional ℂ upper]
    [AddCommGroup pull] [Module ℂ pull] [FiniteDimensional ℂ pull]
    [AddCommGroup sections] [Module ℂ sections] [FiniteDimensional ℂ sections]
    (left : (Fin d → lower) →ₗ[ℂ] pull)
    (right : pull →ₗ[ℂ] (Fin d → upper))
    (hl : Function.Injective left) (hr : Function.Injective right)
    {B : ℝ}
    (lo : |(finrank ℂ lower : ℝ) - finrank ℂ sections| ≤ B)
    (hi : |(finrank ℂ upper : ℝ) - finrank ℂ sections| ≤ B) :
    |(finrank ℂ pull : ℝ) - d * (finrank ℂ sections : ℝ)| ≤ d * B := by
  have l : d * finrank ℂ lower ≤ finrank ℂ pull := by
    simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hl
  have r : finrank ℂ pull ≤ d * finrank ℂ upper := by
    simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hr
  have L : (d : ℝ) * finrank ℂ lower ≤ finrank ℂ pull := by exact_mod_cast l
  have R : (finrank ℂ pull : ℝ) ≤ (d : ℝ) * finrank ℂ upper := by exact_mod_cast r
  have hd : (0 : ℝ) ≤ d := by positivity
  apply abs_le.mpr
  constructor
  · linarith only [L, mul_le_mul_of_nonneg_left (abs_le.mp lo).1 hd]
  · linarith only [R, mul_le_mul_of_nonneg_left (abs_le.mp hi).2 hd]

end Q473Plus.Volume
open Filter Topology
namespace Q473Plus.Volume
theorem normalized_error_tendsto_zero {r : ℕ} {m : ℕ → ℕ} {E : ℕ → ℝ} {C : ℝ}
    (hm : Tendsto m atTop atTop) (he : ∀ᶠ k in atTop, |E k| ≤ C * (m k : ℝ)^r) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * E k) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hu : Tendsto (fun k => ((r+1).factorial : ℝ) * C * (m k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul (((r+1).factorial : ℝ) * C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun k => norm_nonneg _) ?_
  filter_upwards [he, ht.eventually (eventually_gt_atTop 0)] with k hk hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) by positivity)]
  refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp
end Q473Plus.Volume
open Filter Topology Module
namespace Q473Plus.Volume

theorem volume_of_eventual_rank_errors {d r : ℕ}
    (lower upper pull sections : ℕ → Type)
    [∀ k, AddCommGroup (lower k)] [∀ k, Module ℂ (lower k)] [∀ k, FiniteDimensional ℂ (lower k)]
    [∀ k, AddCommGroup (upper k)] [∀ k, Module ℂ (upper k)] [∀ k, FiniteDimensional ℂ (upper k)]
    [∀ k, AddCommGroup (pull k)] [∀ k, Module ℂ (pull k)] [∀ k, FiniteDimensional ℂ (pull k)]
    [∀ k, AddCommGroup (sections k)] [∀ k, Module ℂ (sections k)] [∀ k, FiniteDimensional ℂ (sections k)]
    (left : ∀ k, (Fin d → lower k) →ₗ[ℂ] pull k)
    (right : ∀ k, pull k →ₗ[ℂ] (Fin d → upper k))
    (hl : ∀ k, Function.Injective (left k)) (hr : ∀ k, Function.Injective (right k))
    {m : ℕ → ℕ} {C base : ℝ} (hm : Tendsto m atTop atTop)
    (lo : ∀ᶠ k in atTop, |(finrank ℂ (lower k) : ℝ) - finrank ℂ (sections k)| ≤ C * (m k : ℝ)^r)
    (hi : ∀ᶠ k in atTop, |(finrank ℂ (upper k) : ℝ) - finrank ℂ (sections k)| ≤ C * (m k : ℝ)^r)
    (hs : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base)) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (pull k)) atTop (𝓝 ((d : ℝ) * base)) := by
  have he : ∀ᶠ k in atTop, |(finrank ℂ (pull k) : ℝ) - d * (finrank ℂ (sections k) : ℝ)| ≤
      ((d : ℝ) * C) * (m k : ℝ)^r := by
    filter_upwards [lo, hi] with k a b
    rw [mul_assoc]
    exact rank_error_of_embeddings (sections := sections k) (left k) (right k) (hl k) (hr k) a b
  have h := (normalized_error_tendsto_zero (E := fun k =>
    (finrank ℂ (pull k) : ℝ) - d * (finrank ℂ (sections k) : ℝ)) hm he).add (hs.const_mul (d : ℝ))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with k
  ring

end Q473Plus.Volume

