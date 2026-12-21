import Q473VolumeImageTransition
open Module
namespace Q473Plus.Cad
theorem volumePowerImageKer {A J : Type} [AddCommGroup A] [Module ℂ A]
    {R : J → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (f : ∀ i, A →ₗ[ℂ] R i) (x : ∀ i, R i) (j : ℕ) :
    LinearMap.ker (LinearMap.pi fun i => ((Ideal.span ({x i ^ (j+1)} : Set (R i))).restrictScalars ℂ).mkQ.comp (f i)) ≤
    LinearMap.ker (LinearMap.pi fun i => ((Ideal.span ({x i ^ j} : Set (R i))).restrictScalars ℂ).mkQ.comp (f i)) := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  funext i
  have h := congrFun ha i
  change ((Ideal.span ({x i ^ (j+1)} : Set (R i))).restrictScalars ℂ).mkQ (f i a) = 0 at h
  change ((Ideal.span ({x i ^ j} : Set (R i))).restrictScalars ℂ).mkQ (f i a) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h ⊢
  change f i a ∈ Ideal.span ({x i ^ (j+1)} : Set (R i)) at h
  change f i a ∈ Ideal.span ({x i ^ j} : Set (R i))
  rw [Ideal.mem_span_singleton] at h ⊢
  exact dvd_trans (pow_dvd_pow (x i) (Nat.le_succ j)) h
end Q473Plus.Cad
