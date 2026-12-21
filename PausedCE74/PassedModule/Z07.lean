import W07

namespace Q473.Audit.Z07

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def transpose {L : Type*} [AddCommGroup L] (f : L ≃+ L) :
    (L →+ ℤ) →+ (L →+ ℤ) where
  toFun χ := χ.comp f.toAddMonoidHom
  map_zero' := by ext x; rfl
  map_add' := by intro χ ψ; ext x; rfl

theorem integral_preservation {L : Type*} [AddCommGroup L]
    (μ : L →+ L →+ ℤ) (f : L ≃+ L)
    (polar : (transpose f).comp (μ.comp f.toAddMonoidHom) = μ) :
    ∀ x y, μ (f x) (f y) = μ x y := by
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun polar x) y

theorem metric_of_pullback (Λ : AddSubgroup V)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J F : V →ₗ[ℝ] V)
    (μ : Λ →+ Λ →+ ℤ) (f : Λ ≃+ Λ)
    (realise : ∀ x y : Λ, E x y = (μ x y : ℝ))
    (polar : (transpose f).comp (μ.comp f.toAddMonoidHom) = μ)
    (lift : ∀ x : Λ, (f x : V) = F x)
    (holomorphic : ∀ y, F (J y) = J (F y)) :
    ∀ x y : Λ, W07.riemannMetric E J (f x) (f y) = W07.riemannMetric E J x y := by
  refine W07.lattice_metric Λ spans E J F f lift ?_ holomorphic
  intro x y
  rw [realise, realise, integral_preservation μ f polar x y]

theorem positive_of_hermitian (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (H : V → V → ℂ) (imaginary : ∀ x y, E x y = (H x y).im)
    (linearI : ∀ x y, H x (J y) = Complex.I * H x y)
    (positive : ∀ x : V, x ≠ 0 → 0 < (H x x).re) :
    ∀ x : V, x ≠ 0 → 0 < W07.riemannMetric E J x x := by
  intro x hx
  change 0 < E x (J x)
  rw [imaginary, linearI, Complex.mul_im]
  simpa using positive x hx

end Q473.Audit.Z07
