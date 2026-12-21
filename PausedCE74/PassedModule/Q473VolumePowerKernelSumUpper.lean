import Q473VolumePowerImageKer
import Q473VolumeImageKernelSumUpper
open Filter Module Polynomial
namespace Q473Plus.Cad
variable {J : Type} {R : J → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
noncomputable def volumePowerChartMap {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ∀ i, V →ₗ[ℂ] R i) (x : ∀ i, R i) (j : ℕ) :=
  LinearMap.pi fun i => ((Ideal.span ({x i ^ j} : Set (R i))).restrictScalars ℂ).mkQ.comp (f i)

theorem volumePowerChartZero {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ∀ i, V →ₗ[ℂ] R i) (x : ∀ i, R i) : volumePowerChartMap f x 0 = 0 := by
  apply LinearMap.ext
  intro a
  funext i
  change ((Ideal.span ({x i ^ 0} : Set (R i))).restrictScalars ℂ).mkQ (f i a) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change f i a ∈ Ideal.span ({x i ^ 0} : Set (R i))
  rw [Ideal.mem_span_singleton, pow_zero]
  exact one_dvd _

theorem volumePowerKernelSumUpper
    (r d e : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (A H : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (Z : ℕ → ℕ → Type)
    [∀ j k, AddCommGroup (Z j k)] [∀ j k, Module ℂ (Z j k)]
    [∀ j k, FiniteDimensional ℂ (Z j k)]
    (f : ∀ k i, A k →ₗ[ℂ] R i) (x : ∀ i, R i)    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ j k,
      LinearMap.ker (volumeImageTransition (volumePowerChartMap (f k) x j) (volumePowerChartMap (f k) x (j+1)) (volumePowerImageKer (f k) x j))
        →ₗ[ℂ] (Fin d → H k))
    (support : ∀ j k, LinearMap.ker (principal j k) →ₗ[ℂ] Z j k)
    (err : ℕ → Polynomial ℝ)
    (low : ∀ j < e, (err j).degree < (r : WithBot ℕ))
    (bound : ∀ j < e, ∀ᶠ k in atTop, Function.Injective (support j k) ∧
      (finrank ℂ (Z j k) : ℝ) ≤ (err j).eval (m k : ℝ)) :
    (∑ j ∈ Finset.range e, err j).degree < (r : WithBot ℕ) ∧
    ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (volumePowerChartMap (f k) x e)) : ℝ) ≤
      (e : ℝ) * d * q.eval (m k : ℝ) + (∑ j ∈ Finset.range e, err j).eval (m k : ℝ) := by
  exact volumeImageKernelSumUpper r d e q m A H
    (fun j _ => ∀ i, (R i) ⧸ ((Ideal.span ({x i ^ j} : Set (R i))).restrictScalars ℂ)) Z
    (fun j k => volumePowerChartMap (f k) x j) (fun j k => volumePowerImageKer (f k) x j)
    (Filter.Eventually.of_forall fun k => volumePowerChartZero (f k) x) base principal support err low bound
end Q473Plus.Cad
