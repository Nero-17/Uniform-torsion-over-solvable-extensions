import Mathlib

namespace Q473Plus.CE74.D03

/-- Each numerator is divided by the common positive lattice index. -/
def decode {r n : ℕ} (a : ℕ) (x : Fin n → Fin r → Fin r → ℤ) :
    Fin n → Matrix (Fin r) (Fin r) ℚ :=
  fun k => Matrix.of fun i j => (x k i j : ℚ) / (a : ℚ)

/-- The unit and structure constants refer to the fixed order basis. -/
def actions (r n a bound : ℕ) (unit : Fin n → ℤ)
    (table : Fin n → Fin n → Fin n → ℤ)
    (stable : Matrix (Fin r) (Fin r) ℚ → Prop) [DecidablePred stable] :
    Finset (Fin n → Matrix (Fin r) (Fin r) ℚ) :=
  let entries := Finset.Icc (-((a * bound : ℕ) : ℤ)) (a * bound : ℕ)
  let rows := Fintype.piFinset (fun _ : Fin r => entries)
  let matrices := Fintype.piFinset (fun _ : Fin r => rows)
  let tuples := Fintype.piFinset (fun _ : Fin n => matrices)
  (tuples.image (decode a)).filter fun X =>
    (∑ k, (unit k : ℚ) • X k) = 1 ∧
    (∀ k l, X k * X l = ∑ m, (table k l m : ℚ) • X m) ∧
    ∀ k, stable (X k)

theorem mem_actions {r n a bound : ℕ} (unit : Fin n → ℤ)
    (table : Fin n → Fin n → Fin n → ℤ)
    (stable : Matrix (Fin r) (Fin r) ℚ → Prop) [DecidablePred stable]
    (X : Fin n → Matrix (Fin r) (Fin r) ℚ) :
    X ∈ actions r n a bound unit table stable ↔
      (∃ x : Fin n → Fin r → Fin r → ℤ,
        (∀ k i j, -((a * bound : ℕ) : ℤ) ≤ x k i j ∧
          x k i j ≤ ((a * bound : ℕ) : ℤ)) ∧ decode a x = X) ∧
      (∑ k, (unit k : ℚ) • X k) = 1 ∧
      (∀ k l, X k * X l = ∑ m, (table k l m : ℚ) • X m) ∧
      ∀ k, stable (X k) := by
  simp only [actions, Finset.mem_filter, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_Icc]

end Q473Plus.CE74.D03
