import Kummer473FiniteInertiaFiber106
namespace Q473.Kummer473
open AlgebraicGeometry CategoryTheory Finset
open scoped Classical

theorem infiniteInertiaFiber106 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ)
    (ε v : ℝ) (hε : 0 < ε) (hv : 0 < v) {b : ℕ} (deg : ∀ x : C, f x = y → ε * (e x : ℝ) * v < 1 →
      Module.finrank K (C.residueField x) ≤ b) :
    (∑ x ∈ fiber.toFinset.filter (fun x => ε * (e x : ℝ) * v < 1 ∧ IsClosed ({x} : Set C) ∧
        FiniteDimensional K (C.residueField x)), e x * Module.finrank K (C.residueField x))
      ≤ fiber.toFinset.card * (⌈1 / (ε*v)⌉₊ * b) := by
  have hr : ∀ x : C, f x = y → x ∈ {x | ε * (e x : ℝ) * v < 1} → e x ≤ ⌈1 / (ε*v)⌉₊ := by
    intro x _ hx
    change ε * (e x : ℝ) * v < 1 at hx
    have hh : (e x : ℝ) < 1 / (ε*v) := by
      apply (lt_div_iff₀ (mul_pos hε hv)).mpr
      simpa only [mul_comm ε (e x : ℝ), mul_assoc] using hx
    have hb := hh.le.trans (Nat.le_ceil (1 / (ε*v)))
    exact_mod_cast hb
  simpa only [Set.mem_setOf_eq] using
    markedFiberBound102 (d := ⌈1 / (ε*v)⌉₊) (K := K) f y fiber {x | ε * (e x : ℝ) * v < 1} e hr deg

end Q473.Kummer473
