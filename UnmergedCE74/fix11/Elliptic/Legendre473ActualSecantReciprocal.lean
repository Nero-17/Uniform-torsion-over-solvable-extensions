import Legendre473SecantReciprocalGlue
import Legendre473InversePair
import Legendre473BaseEquiv

namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem actual_secant_reciprocal {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : Chart false →ₐ[ℚ] R) (d j e : R)
    (hd : (q (x false)-p (x false))*d = 1)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1) :
    Spec.map (CommRingCat.ofHom (secantEval p q d hd).toRingHom) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom (inversePairEval p q j e hj he).toRingHom) ≫ legendreInr := by
  have ht : ((q (x false)-p (x false))*j)*(q (y false)-p (y false)) =
      q (x false)-p (x false) := by
    rw [mul_assoc, mul_comm j, hj, mul_one]
  refine secant_reciprocal_glue p q d _ e hd ht he (inversePairEval p q j e hj he) ?_ ?_
  · unfold inversePairEval
    exact chartEval_x _ _ _ _
  · unfold inversePairEval
    rw [chartEval_y]
    unfold inversePairC inversePairA
    ring

variable {K : Type} [Field K] [Algebra ℚ K]
    (p q : Chart false →ₐ[ℚ] K) (d j e : K)
    (hd : (q (x false)-p (x false))*d = 1)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)

theorem actual_secant_reciprocal_field :
    fieldChart (secantEval p q d hd) = fieldChart (inversePairEval p q j e hj he) := by
  apply Over.OverMorphism.ext
  exact actual_secant_reciprocal p q d j e hd hj he

theorem actual_secant_reciprocal_plus (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget) :
    (prod.lift (fieldChart p) (fieldChart q) ≫ plus = fieldChart (secantEval p q d hd)) ↔
    (prod.lift (fieldChart p) (fieldChart q) ≫ plus =
      fieldChart (inversePairEval p q j e hj he)) := by
  rw [actual_secant_reciprocal_field p q d j e hd hj he]

end Q473.Legendre473
