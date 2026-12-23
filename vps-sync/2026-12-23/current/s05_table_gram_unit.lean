import Mathlib

namespace Q473.TableGram

theorem gram_det_unit {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ι → V) (hv : LinearIndependent ℝ v) (G : Matrix ι ι ℤ)
    (hg : ∀ i j, (G i j : ℝ) = inner ℝ (v i) (v j)) :
    0 < G.det ∧ IsUnit ((G.map (Int.castRingHom ℚ)).det) := by
  have he : (Int.castRingHom ℝ).mapMatrix G = Matrix.gram ℝ v := by
    ext i j
    exact hg i j
  have hr : 0 < (G.det : ℝ) := by
    change 0 < (Int.castRingHom ℝ) G.det
    rw [RingHom.map_det, he]
    exact (Matrix.posDef_gram_of_linearIndependent hv).det_pos
  have hz : 0 < G.det := by exact_mod_cast hr
  refine ⟨hz, ?_⟩
  change IsUnit (((Int.castRingHom ℚ).mapMatrix G).det)
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  change (G.det : ℚ) ≠ 0
  exact_mod_cast hz.ne'

end Q473.TableGram
#print axioms Q473.TableGram.gram_det_unit
