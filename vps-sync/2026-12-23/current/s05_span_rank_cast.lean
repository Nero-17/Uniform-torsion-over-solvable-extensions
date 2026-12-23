import Mathlib

namespace Q473.S05.SpanRankCast

open Module Submodule

theorem finrank_span_cast {n : Type*} [Finite n] (A : Set (n → ℚ)) :
    finrank ℝ (span ℝ ((fun x : n → ℚ => fun i => (x i : ℝ)) '' A)) =
      finrank ℚ (span ℚ A) := by
  let j := (Algebra.linearMap ℚ ℝ).compLeft n
  have h : IsBaseChange ℝ j := (IsBaseChange.linearMap ℚ ℝ).finitePow n
  have hmap : ((span ℚ A).baseChange ℝ).map h.equiv.toLinearMap =
      span ℝ ((fun x : n → ℚ => fun i => (x i : ℝ)) '' A) := by
    rw [Submodule.baseChange_span, Submodule.map_span, Set.image_image]
    have he : (fun x : n → ℚ =>
        h.equiv.toLinearMap (TensorProduct.mk ℚ ℝ (n → ℚ) 1 x)) =
        (fun x : n → ℚ => fun i => (x i : ℝ)) := by
      funext x
      change h.equiv (TensorProduct.tmul ℚ (1 : ℝ) x) = _
      rw [h.equiv_tmul, one_smul]
      funext i
      change algebraMap ℚ ℝ (x i) = _
      simp
    rw [he]
  rw [← hmap, h.equiv.finrank_map_eq,
    ← (Submodule.toBaseChange.toLinearEquiv ℝ (span ℚ A)).finrank_eq,
    Module.finrank_baseChange]

end Q473.S05.SpanRankCast
