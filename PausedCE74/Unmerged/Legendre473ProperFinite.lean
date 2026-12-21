import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open Polynomial

theorem chart_finite (b : Bool) :
    (aeval (x b) : ℚ[X] →ₐ[ℚ] Chart b).toRingHom.Finite := by
  let f : ℚ[X] →ₐ[ℚ] Chart b := aeval (x b)
  have hx : f X = x b := aeval_X _
  have hy : ∃ p : ℚ[X], y b ^ 2 = f p := by
    have h := chart_equation b
    cases b
    · refine ⟨X * (X - 1) * (X - 3), ?_⟩
      simp only [map_mul, map_sub, map_one, map_ofNat, hx]
      apply sub_eq_zero.mp
      simpa [equation, x, y, map_ofNat] using h
    · refine ⟨X * (1 - X) * (1 - 3 * X), ?_⟩
      simp only [map_mul, map_sub, map_one, map_ofNat, hx]
      apply sub_eq_zero.mp
      simpa [equation, x, y, map_ofNat] using h
  obtain ⟨r, hr⟩ := hy
  have gen (z : Chart b) : ∃ p q : ℚ[X], z = f p + f q * y b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ∃ p q : ℚ[X], chartQuot b a = f p + f q * y b
    induction a using MvPolynomial.induction_on with
    | C c =>
      refine ⟨C c, 0, ?_⟩
      rw [map_zero, zero_mul, add_zero]
      exact (chartQuot b).commutes c |>.trans (f.commutes c).symm
    | add a d ha hd =>
      obtain ⟨p, q, hp⟩ := ha
      obtain ⟨s, t, hs⟩ := hd
      refine ⟨p + s, q + t, ?_⟩
      rw [map_add, hp, hs, map_add, map_add]
      ring
    | mul_X a i ha =>
      obtain ⟨p, q, hp⟩ := ha
      rw [map_mul, hp]
      fin_cases i
      · refine ⟨p * X, q * X, ?_⟩
        rw [map_mul, map_mul, hx]
        change (f p + f q * y b) * x b = _
        ring
      · refine ⟨q * r, p, ?_⟩
        rw [map_mul, ← hr]
        change (f p + f q * y b) * y b = _
        ring
  let : Algebra ℚ[X] (Chart b) := f.toRingHom.toAlgebra
  change Module.Finite ℚ[X] (Chart b)
  classical
  constructor
  refine ⟨{1, y b}, ?_⟩
  apply top_unique
  intro z _
  obtain ⟨p, q, hz⟩ := gen z
  have eq : z = p • (1 : Chart b) + q • y b := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact hz
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end Q473.Legendre473

