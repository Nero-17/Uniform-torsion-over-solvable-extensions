import TowerDivisorClear
import HilbertEvaluationList

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily
noncomputable section

theorem tower_clear_divisors_downstream {K V I : Type*} [Field K]
    (g : V → K) (ord : I → K → ℤ) (A D : I → ℤ) (m : ℕ)
    (ample : Set K)
    (mul_ord : ∀ i x y, x ≠ 0 → y ≠ 0 →
      ord i (x * y) = ord i x + ord i y)
    (mem_ample : ∀ x, x ∈ ample ↔
      x = 0 ∨ ∀ i, 0 ≤ ord i x + (m : ℤ) * A i)
    (t : K) (ht : t ≠ 0)
    (shift : ∀ i, D i ≤ ord i t + A i)
    (regular : ∀ z, g z ≠ 0 → ∀ i, 0 ≤ ord i (g z) + (m : ℤ) * D i) :
    ∃ c : K, c ≠ 0 ∧ ∀ z, c * g z ∈ ample :=
  Q473Plus.Cad.tower_clear_divisors g ord A D m ample mul_ord mem_ample t ht shift regular

end
end Q473Plus.Effect.Payload
