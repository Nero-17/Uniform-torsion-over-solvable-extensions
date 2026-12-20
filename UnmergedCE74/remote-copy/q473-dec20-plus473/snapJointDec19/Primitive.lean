import Mathlib

namespace Q473

theorem primitive_representative {R K ι : Type*}
    [CommRing R] [Field K] [Fintype ι]
    (f : R →+* K) (hf : Function.Injective f)
    (hval : ∀ x y : K, (∃ r : R, x = f r * y) ∨ (∃ r : R, y = f r * x))
    (v : ι → K) (hv : ∃ i, v i ≠ 0) :
    ∃ (j : ι) (w : ι → R), v j ≠ 0 ∧ w j = 1 ∧ ∀ i, v i = f (w i) * v j := by
  classical
  obtain ⟨k, hk⟩ := hv
  have aux : ∀ s : Finset ι, ∃ j : ι, v j ≠ 0 ∧
      ∀ i ∈ s, ∃ r : R, v i = f r * v j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨k, hk, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨j, hj, h⟩ := ih
      rcases hval (v a) (v j) with ha | ⟨b, hb⟩
      · refine ⟨j, hj, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ha
        · exact h i hi
      · refine ⟨a, ?_, ?_⟩
        · intro hz
          exact hj (by rw [hb, hz, mul_zero])
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact ⟨1, by rw [map_one, one_mul]⟩
          · obtain ⟨r, hr⟩ := h i hi
            exact ⟨r * b, by rw [hr, hb, map_mul, mul_assoc]⟩
  obtain ⟨j, hj, h⟩ := aux Finset.univ
  choose w hw using fun i => h i (Finset.mem_univ i)
  refine ⟨j, w, hj, hf ?_, hw⟩
  apply mul_right_cancel₀ hj
  rw [map_one, one_mul]
  exact (hw j).symm

end Q473
