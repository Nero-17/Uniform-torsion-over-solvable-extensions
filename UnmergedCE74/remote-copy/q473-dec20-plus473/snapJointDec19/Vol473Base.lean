import Mathlib

namespace CEVolume

/-- Coefficients at the prime divisors of the fixed normalisation.
The ambient divisor is the pullback to X' before the short-ray correction. -/
theorem fixedCoverDivisor {X Y : Type*} [DecidableEq X]
    (π : Y → X) (e : Y → ℕ) (s : X → ℕ)
    (shortFinite : Finset X) (ambient : X → ℚ) (m : ℕ)
    (ram : ∀ y, π y ∈ shortFinite → e y = s (π y))
    (pos : ∀ v ∈ shortFinite, 0 < s v) :
    (fun y => (m : ℚ) * e y *
      (ambient (π y) - ∑ v ∈ shortFinite,
        if π y = v then (1 : ℚ) / s v else 0)) =
    (fun y => (m : ℚ) * e y * ambient (π y) -
      if π y ∈ shortFinite then (m : ℚ) else 0) := by
  funext y
  simp only [Finset.sum_ite_eq]
  by_cases hy : π y ∈ shortFinite
  · have hs : (s (π y) : ℚ) ≠ 0 := by exact_mod_cast (pos _ hy).ne'
    simp only [hy, ↓reduceIte, ram y hy]
    field_simp
  · simp [hy]

/-- Orders of residual logarithmic forms on the common refinement suffice
for the corrected divisor on the fixed normalisation. -/
theorem fixedCoverOrders {X Y : Type*} [DecidableEq X]
    (π : Y → X) (e : Y → ℕ) (s : X → ℕ)
    (shortFinite : Finset X) (ambient : X → ℚ) (m : ℕ)
    (ram : ∀ y, π y ∈ shortFinite → e y = s (π y))
    (pos : ∀ v ∈ shortFinite, 0 < s v) (ord : Y → ℚ)
    (logarithmic : ∀ y, 0 ≤ ord y + (m : ℚ) * e y * ambient (π y))
    (regular : ∀ y, π y ∈ shortFinite →
      (m : ℚ) ≤ ord y + (m : ℚ) * e y * ambient (π y)) :
    ∀ y, 0 ≤ ord y + (m : ℚ) * e y *
      (ambient (π y) - ∑ v ∈ shortFinite,
        if π y = v then (1 : ℚ) / s v else 0) := by
  intro y
  have h := congrFun (fixedCoverDivisor π e s shortFinite ambient m ram pos) y
  rw [h, ← add_sub_assoc, sub_nonneg]
  split
  · exact regular y ‹_›
  · exact logarithmic y

/-- At a point of a marked component all omitted local equations are
units. Consequently the full and marked ideals agree to every order. -/
theorem markedPullbackIdeal {R C : Type*} [CommRing R] [DecidableEq C]
    (marked omitted : Finset C) (disj : Disjoint marked omitted)
    (equation : C → R) (e : C → ℕ)
    (away : ∀ c ∈ omitted, IsUnit (equation c)) (j : ℕ) :
    (Ideal.span {∏ c ∈ marked ∪ omitted, equation c ^ e c} : Ideal R) ^ j =
    (Ideal.span {∏ c ∈ marked, equation c ^ e c} : Ideal R) ^ j := by
  classical
  rw [Finset.prod_union disj]
  have hu : IsUnit (∏ c ∈ omitted, equation c ^ e c) := by
    clear disj
    induction omitted using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact ((away a (Finset.mem_insert_self _ _)).pow _).mul
        (ih (fun c hc => away c (Finset.mem_insert_of_mem hc)))
  rw [← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr hu, Ideal.mul_top]

end CEVolume
