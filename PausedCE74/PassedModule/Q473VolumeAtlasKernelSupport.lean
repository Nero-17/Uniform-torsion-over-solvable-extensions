import Q473VolumeAtlasJointPowerUpper
open Filter Module Polynomial Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volumeAtlasKernelSupport {I C : Type} {R : I → Type}
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    (chart : ∀ k i, A k →ₗ[ℂ] R i) (x : ∀ i, R i) (n : I → ℕ)
    (tag : I → Option C) (marked : Finset C)
    (e d : C → ℕ) (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (B : ∀ k, BoundaryAtlas (chart k) (fun i => x i ^ n i) (m k))
    [∀ k, FiniteDimensional ℂ (B k).sections]
    (thickness : ∀ c ∈ marked, ∀ i, tag i = some c → n i = e c)
    (covered : ∀ i, ¬IsUnit (x i) → ∃ c : ↥marked, tag i = some c.val)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (Z : ↥marked → ℕ → ℕ → Type)
    [∀ c j k, AddCommGroup (Z c j k)] [∀ c j k, Module ℂ (Z c j k)]
    [∀ c j k, FiniteDimensional ℂ (Z c j k)]
    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ (c : ↥marked) (j k : ℕ),
      let f := volumeMatchedCoordinate (B k).sections tag c.val
      let y := fun i : {i // tag i = some c.val} =>
        Ideal.Quotient.mk (Ideal.span ({x i.val ^ n i.val} : Set (R i.val))) (x i.val)
      LinearMap.ker (volumeImageTransition (volumePowerChartMap f y j)
        (volumePowerChartMap f y (j+1)) (volumePowerImageKer f y j)) →ₗ[ℂ] (Fin (d c.val) → H k))
    (support : ∀ c j k, LinearMap.ker (principal c j k) →ₗ[ℂ] Z c j k)
    (err : ↥marked → ℕ → Polynomial ℝ)
    (low : ∀ c : ↥marked, ∀ j < e c.val, (err c j).degree < (r : WithBot ℕ))
    (bound : ∀ c : ↥marked, ∀ j < e c.val, ∀ᶠ k in atTop,
      Function.Injective (support c j k) ∧
      (finrank ℂ (Z c j k) : ℝ) ≤ (err c j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (LinearMap.pi fun c : ↥marked =>
        volumeMarkedPowerProjection (B k).sections tag
          (fun i => Ideal.Quotient.mk (Ideal.span ({x i ^ n i} : Set (R i))) (x i)) e c.val)) : ℝ) ≤
        (finrank ℂ (B k).sections : ℝ) ∧ (finrank ℂ (B k).sections : ℝ) ≤
        ((∑ c ∈ marked, e c * d c : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  refine volumeAtlasJointPowerUpper chart x n tag marked e d r q m B thickness ?_ err ?_
  · intro i hi
    by_contra h
    exact hi (covered i h)
  · intro c
    exact volumePowerKernelSumUpper r (d c.val) (e c.val) q m
      (fun k => ↥(B k).sections) H (Z c)
      (fun k => volumeMatchedCoordinate (B k).sections tag c.val)
      (fun i => Ideal.Quotient.mk (Ideal.span ({x i.val ^ n i.val} : Set (R i.val))) (x i.val))
      base (principal c) (support c) (err c) (low c) (bound c)
end Q473Plus.Cad
