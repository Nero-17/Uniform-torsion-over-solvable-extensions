import Legendre473GlueMap
import Legendre473AddShiftEval
import Legendre473AddRecipEval

noncomputable section
namespace Q473.Legendre473
open Q473.Variety.Legendre473

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem factor_chart_overlap (f : Chart false →ₐ[ℚ] R) (g : Chart true →ₐ[ℚ] R)
    (hx : f (x false) * g (x true) = 1)
    (hy : g (y true) = f (y false) * g (x true) ^ 2) :
    ∃ l : Overlap false →ₐ[ℚ] R,
      (∀ z, l (algebraMap (Chart false) (Overlap false) z) = f z) ∧
      l.comp (chartTransition false) = g := by
  have hu : IsUnit (f (x false)) :=
    ⟨⟨_, g (x true), hx, (mul_comm _ _).trans hx⟩, rfl⟩
  let l : Overlap false →ₐ[ℚ] R := IsLocalization.Away.liftAlgHom (x false) hu
  have hl (z : Chart false) : l (algebraMap (Chart false) (Overlap false) z) = f z := by
    unfold l
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hi : l (invX false) = g (x true) := by
    have hmul : f (x false) * l (invX false) = 1 := by
      rw [← hl (x false), ← map_mul]
      exact (congrArg l (ox_invX false)).trans (map_one l)
    calc
      l (invX false) = (f (x false) * g (x true)) * l (invX false) := by rw [hx, one_mul]
      _ = g (x true) * (f (x false) * l (invX false)) := by rw [mul_comm (f (x false)), mul_assoc]
      _ = g (x true) := by rw [hmul, mul_one]
  refine ⟨l, hl, chart_ext ?_ ?_⟩
  · change l (chartTransition false (x (!false))) = g (x true)
    rw [chartTransition_X, hi]
  · change l (chartTransition false (y (!false))) = g (y true)
    rw [chartTransition_Y, map_mul, map_pow, hi, hy]
    exact congrArg (fun z => z * g (x true) ^ 2) (hl (y false))

theorem shift_chart_overlap (r s t a b c d e : R)
    (hs : r + s + t = 4) (hp : r*s + r*t + s*t = 3) (hz : r*s*t = 0)
    (hc : c^2 = b*a*(a-b)*(a-3*b)) (hd : (a-r*b)*d = 1)
    (he : shiftXNum r s t a b * e = 1) :
    let f := shiftEval r s t a b c d hs hp hz hc hd
    let g := shiftRecipEval r s t hs hp hz a b c e hc he
    ∃ l : Overlap false →ₐ[ℚ] R,
      (∀ z, l (algebraMap (Chart false) (Overlap false) z) = f z) ∧
      l.comp (chartTransition false) = g := by
  dsimp only
  apply factor_chart_overlap
  · rw [(shiftEval_coordinates r s t a b c d hs hp hz hc hd).1, shiftRecipEval_x]
    unfold shiftDen
    calc
      _ = ((a-r*b)*d) * (shiftXNum r s t a b * e) := by ring
      _ = 1 := by rw [hd, he, one_mul]
  · rw [(shiftEval_coordinates r s t a b c d hs hp hz hc hd).2, shiftRecipEval_x,
      shiftRecipEval_y]
    unfold shiftDen
    symm
    calc
      _ = shiftYNum r s t c * e^2 * ((a-r*b)*d)^2 := by ring
      _ = _ := by rw [hd, one_pow, mul_one]

end Q473.Legendre473
