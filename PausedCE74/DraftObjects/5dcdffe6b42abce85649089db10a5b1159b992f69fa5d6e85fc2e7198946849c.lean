import Kummer473ResidueDegree83
namespace Q473.Kummer473
open AlgebraicGeometry CategoryTheory Finset
open scoped Classical

theorem markedFiberBound102 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (mark : Set C) (e : C → ℕ)
    {d b : ℕ} (ram : ∀ x : C, f x = y → x ∈ mark → e x ≤ d)
    (deg : ∀ x : C, f x = y → x ∈ mark → Module.finrank K (C.residueField x) ≤ b) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark ∧ IsClosed ({x} : Set C) ∧
        FiniteDimensional K (C.residueField x)), e x * Module.finrank K (C.residueField x))
      ≤ fiber.toFinset.card * (d*b) := by
  let s := fiber.toFinset.filter (fun x => x ∈ mark ∧ IsClosed ({x} : Set C) ∧
        FiniteDimensional K (C.residueField x))
  calc
    _ ≤ ∑ _x ∈ s, d*b := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      have hxy : f x = y := Set.Finite.mem_toFinset.mp hx
      exact Nat.mul_le_mul (ram x hxy hm.1) (deg x hxy hm.1)
    _ = s.card * (d*b) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))

end Q473.Kummer473
