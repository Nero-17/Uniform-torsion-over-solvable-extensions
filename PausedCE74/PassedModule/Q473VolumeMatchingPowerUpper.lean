import Q473VolumePowerKernelSumUpper
import Q473VolumeAtlasTaggedImage
open Filter Module Polynomial Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

variable {I C : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]

noncomputable def volumeMatchedCoordinate (S : Submodule ℂ (∀ i, R i))
    (tag : I → Option C) (c : C) (i : {i // tag i = some c}) : S →ₗ[ℂ] R i.val :=
  (LinearMap.proj i.val).comp S.subtype

theorem volumeMatchedTopRank (S : Submodule ℂ (∀ i, R i)) [FiniteDimensional ℂ S]
    (tag : I → Option C) (c : C) (x : ∀ i, R i) (e : ℕ) (nil : ∀ i, x i ^ e = 0) :
    finrank ℂ (LinearMap.range (volumeBranchRestriction S tag c)) =
    finrank ℂ (LinearMap.range (volumePowerChartMap (volumeMatchedCoordinate S tag c)
      (fun i => x i.val) e)) := by
  let f := volumePowerChartMap (volumeMatchedCoordinate S tag c) (fun i => x i.val) e
  have he : LinearMap.ker f = LinearMap.ker (volumeBranchRestriction S tag c) := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]
    apply forall_congr'
    intro i
    change ((Ideal.span ({x i.val ^ e} : Set (R i.val))).restrictScalars ℂ).mkQ
      (a.val i.val) = 0 ↔ a.val i.val = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change a.val i.val ∈ Ideal.span ({x i.val ^ e} : Set (R i.val)) ↔ _
    rw [Ideal.mem_span_singleton, nil, zero_dvd_iff]
  have hf := f.finrank_range_add_finrank_ker
  rw [he] at hf
  exact Nat.add_right_cancel ((volumeBranchRestriction S tag c).finrank_range_add_finrank_ker.trans hf.symm)

theorem volumeMatchedPowerUpper
    (r d e : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (S : ℕ → Submodule ℂ (∀ i, R i)) [∀ k, FiniteDimensional ℂ (S k)]
    (tag : I → Option C) (c : C) (x : ∀ i, R i) (nil : ∀ i, x i ^ e = 0)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (Z : ℕ → ℕ → Type) [∀ j k, AddCommGroup (Z j k)] [∀ j k, Module ℂ (Z j k)]
    [∀ j k, FiniteDimensional ℂ (Z j k)]
    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ j k, LinearMap.ker (volumeImageTransition
      (volumePowerChartMap (volumeMatchedCoordinate (S k) tag c) (fun i => x i.val) j)
      (volumePowerChartMap (volumeMatchedCoordinate (S k) tag c) (fun i => x i.val) (j+1))
      (volumePowerImageKer (volumeMatchedCoordinate (S k) tag c) (fun i => x i.val) j))
        →ₗ[ℂ] (Fin d → H k))
    (support : ∀ j k, LinearMap.ker (principal j k) →ₗ[ℂ] Z j k)
    (err : ℕ → Polynomial ℝ) (low : ∀ j < e, (err j).degree < (r : WithBot ℕ))
    (bound : ∀ j < e, ∀ᶠ k in atTop, Function.Injective (support j k) ∧
      (finrank ℂ (Z j k) : ℝ) ≤ (err j).eval (m k : ℝ)) :
    (∑ j ∈ Finset.range e, err j).degree < (r : WithBot ℕ) ∧
    ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (volumeBranchRestriction (S k) tag c)) : ℝ) ≤
      (e : ℝ) * d * q.eval (m k : ℝ) + (∑ j ∈ Finset.range e, err j).eval (m k : ℝ) := by
  obtain ⟨hd, hu⟩ := volumePowerKernelSumUpper r d e q m (fun k => ↥(S k)) H Z
    (fun k => volumeMatchedCoordinate (S k) tag c)
    (fun i => x i.val) base principal support err low bound
  refine ⟨hd, ?_⟩
  filter_upwards [hu] with k hk
  rw [volumeMatchedTopRank (S k) tag c x e nil]
  exact hk

theorem volumeAtlasPowerNil (x : ∀ i, R i) (e : ℕ) (i : I) :
    (Ideal.Quotient.mk (Ideal.span ({x i ^ e} : Set (R i))) (x i)) ^ e = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end Q473Plus.Cad
