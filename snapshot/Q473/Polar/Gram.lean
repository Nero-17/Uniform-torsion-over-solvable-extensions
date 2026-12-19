import Mathlib

/-!
For a rational basis of short integral vectors, row k of the Gram matrix
records pairing with the k-th vector. Pairing a product with these vectors
then gives the Gram matrix times the column of its structure constants.
-/

namespace Q473.Polar

/-- Recover one column of structure constants from the integer pairings. -/
theorem recover_product_coordinates {n : ℕ}
    (gram : Matrix (Fin n) (Fin n) ℤ) (hdet : gram.det ≠ 0)
    (pairings : Fin n → ℤ) (coordinates : Fin n → ℚ)
    (hpair : ((Int.castRingHom ℚ).mapMatrix gram).mulVec coordinates =
      fun k => (pairings k : ℚ)) :
    ((Int.castRingHom ℚ).mapMatrix gram)⁻¹.mulVec (fun k => (pairings k : ℚ)) =
      coordinates := by
  have hunit : IsUnit ((Int.castRingHom ℚ).mapMatrix gram).det := by
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hdet
  rw [← hpair, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Fix the rank and the two entry bounds. The set of all rational multiplication
tables compatible with these bounded integral data is finite. -/
theorem finite_rational_multiplication_tables (n : ℕ) (gramBound tripleBound : ℤ) :
    {table : Fin n → Fin n → Fin n → ℚ |
      ∃ (gram : Matrix (Fin n) (Fin n) ℤ) (triple : Fin n → Fin n → Fin n → ℤ),
        gram.det ≠ 0 ∧
        (∀ i j, |gram i j| ≤ gramBound) ∧
        (∀ i j k, |triple i j k| ≤ tripleBound) ∧
        ∀ i j, ((Int.castRingHom ℚ).mapMatrix gram).mulVec (table i j) =
          fun k => (triple i j k : ℚ)}.Finite := by
  classical
  let recover :
      (Fin n → Fin n → Set.Icc (-gramBound) gramBound) ×
      (Fin n → Fin n → Fin n → Set.Icc (-tripleBound) tripleBound) →
      Fin n → Fin n → Fin n → ℚ :=
    fun data i j =>
      ((Int.castRingHom ℚ).mapMatrix
        (Matrix.of fun k l => (data.1 k l).val))⁻¹.mulVec
          (fun k => ((data.2 i j k).val : ℚ))
  refine (Set.finite_range recover).subset ?_
  rintro table ⟨gram, triple, hdet, hgram, htriple, hpair⟩
  refine ⟨(fun i j => ⟨gram i j, abs_le.mp (hgram i j)⟩,
    fun i j k => ⟨triple i j k, abs_le.mp (htriple i j k)⟩), ?_⟩
  funext i j
  exact recover_product_coordinates gram hdet (triple i j) (table i j) (hpair i j)

end Q473.Polar
