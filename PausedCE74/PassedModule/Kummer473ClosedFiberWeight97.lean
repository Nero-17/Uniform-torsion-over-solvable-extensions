import Kummer473ResidueDegree83
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem closedFiberWeight97 {K : Type} [Field K] (C : Scheme.{0})
    [∀ x : C, Algebra K (C.residueField x)] {n b d : ℕ}
    (p : Fin n → {x : C // IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x)})
    (e : C → ℕ) (ram : ∀ i, e (p i).val ≤ d)
    (degree : ∀ i, Module.finrank K (C.residueField (p i).val) ≤ b) :
    (∑ x ∈ univ.image (fun i => (p i).val),
      (univ.filter fun i => (p i).val = x).card *
        (e x * Module.finrank K (C.residueField x))) ≤ n * (d*b) ∧
    (∑ x ∈ univ.image (fun i => (p i).val),
      (univ.filter fun i => (p i).val = x).card *
        Module.finrank K (C.residueField x)) ≤ n * b := by
  refine ⟨?_, markedResidueDegree83 (K := K) C (fun i => (p i).val) degree⟩
  rw [← markedDegreeSum83 (fun i => (p i).val)
    (fun x => e x * Module.finrank K (C.residueField x))]
  calc
    _ ≤ ∑ _i : Fin n, d*b := Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul (ram i) (degree i)
    _ = _ := by simp

end Q473.Kummer473
