import Q473Plus.Surface.Quadratic

namespace Q473Plus.Surface
open QuadraticAlgebra

theorem s03_638_coord {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {D : ℤ_[p]} (hD : IsUnit D) (_hns : ¬ IsSquare D) :
    ∃ x : QuadraticAlgebra ℤ_[p] D 0,
      x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩ ∧
      (∀ y : QuadraticAlgebra ℤ_[p] D 0,
        y * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩ → y = x) ∧
      x.norm = 1 ∧
      (∃ u : QuadraticAlgebra ℤ_[p] D 0, IsUnit u ∧ x - 1 = p * u) ∧
      (1 - D * (p : ℤ_[p])^2) * x.re = 1 + D * (p : ℤ_[p])^2 ∧
      (1 - D * (p : ℤ_[p])^2) * x.im = 2 * (p : ℤ_[p]) := by
  obtain ⟨x,hn,hx,hu⟩ := quad_principal_exists (p := p) (by omega) hD
  have hr := congrArg QuadraticAlgebra.re hx
  have hi := congrArg QuadraticAlgebra.im hx
  simp only [re_mul, im_mul] at hr hi
  refine ⟨x,hx,?_,hn,hu,?_,?_⟩
  · intro y hy
    have hv : IsUnit (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) := by
      rw [isUnit_iff_norm_isUnit, unit_residue]
      simp [norm_def]
    obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hv
    have h := congrArg (fun z => z * e) (hy.trans hx.symm)
    simpa only [mul_assoc, he, mul_one] using h
  · linear_combination hr + D * (p : ℤ_[p]) * hi
  · linear_combination hi + (p : ℤ_[p]) * hr

end Q473Plus.Surface
