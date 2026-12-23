import Mathlib

namespace Q473.CE74

theorem s11_b2741_intlocal (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U : Set (Matrix (Fin n) (Fin n) ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ S : Set (Matrix (Fin n) (Fin n) ℝ),
        S ⊆ {y | ∀ i j, ∃ z : ℤ, y i j = (z : ℝ)} → (U ∩ S).Finite := by
  classical
  let I := fun i j => Set.Ioo (x i j - 1) (x i j + 1)
  let U : Set (Matrix (Fin n) (Fin n) ℝ) :=
    ⋂ i, ⋂ j, (fun y : Matrix (Fin n) (Fin n) ℝ => y i j) ⁻¹' I i j
  refine ⟨U, ?_, ?_, ?_⟩
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_Ioo.preimage (by fun_prop)
  · simp [U, I, Set.mem_Ioo]
  · intro S hS
    let B := fun i j => Finset.Icc ⌊x i j - 1⌋ ⌊x i j + 1⌋
    let f : (∀ i j, ↥(B i j)) → Matrix (Fin n) (Fin n) ℝ :=
      fun a => Matrix.of fun i j => ((a i j).val : ℝ)
    apply (Set.finite_range f).subset
    rintro y ⟨hy, hys⟩
    have hint : ∀ i j, ∃ z : ℤ, y i j = (z : ℝ) := hS hys
    choose z hz using hint
    have hb (i j : Fin n) : z i j ∈ B i j := by
      have h : x i j - 1 < y i j ∧ y i j < x i j + 1 :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hy i) j
      rw [hz] at h
      apply Finset.mem_Icc.mpr
      exact ⟨by simpa using Int.floor_mono h.1.le,
        by simpa using Int.floor_mono h.2.le⟩
    refine ⟨fun i j => ⟨z i j, hb i j⟩, ?_⟩
    ext i j
    exact (hz i j).symm

end Q473.CE74
