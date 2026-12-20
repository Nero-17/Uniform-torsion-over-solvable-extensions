import Q473Plus.Surface.AdelicQuadratic
import Q473Plus.Surface.Imaginary

namespace Q473Plus.Surface
open QuadraticAlgebra

/-- The same nonsquare and unit supply the frame denominators and all positive
    powers used in the surface profile. -/
theorem surface_nonsquare_frame_data {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ D : ℤ_[p], ¬ IsSquare (PadicInt.toZMod D) ∧
      ∃ e f q : ℤ_[p], ((1 : ℤ_[p])^2 - D * (-(p : ℤ_[p]))^2) * e = 1 ∧
        D * f = 1 ∧ 2 * q = 1 ∧
        ∃ x : QuadraticAlgebra ℤ_[p] D 0, x.norm = 1 ∧
          x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩ ∧
          (∀ n : ℕ, IsUnit (x^n).re) ∧
          (∀ n : ℕ, n ≠ 0 →
            (p : ℤ_[p])^(multiplicity p n + 1) ∣ (x^n).im ∧
            (x^n).im ∣ (p : ℤ_[p])^(multiplicity p n + 1)) := by
  obtain ⟨D, hD, hn⟩ := quadChoose hp
  have h₂ : IsUnit (2 : ℤ_[p]) := by
    simpa using (unit_number (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have hv : IsUnit ((1 : ℤ_[p])^2 - D * (-(p : ℤ_[p]))^2) := by
    rw [unit_residue]
    simp
  obtain ⟨e, he⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨f, hf⟩ := isUnit_iff_exists_inv.mp hD
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp h₂
  obtain ⟨x, hx, hratio, u, hu, hdiff⟩ := quad_principal_exists (by omega) hD
  refine ⟨D, hn, e, f, q, he, hf, hq, x, hx, hratio, principal_real x ⟨u, hdiff⟩, ?_⟩
  intro n h
  exact principal_imaginary (by omega) x hx ⟨u, hu, hdiff⟩ h

end Q473Plus.Surface
