import Legendre473AddEval
import Legendre473GlueScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry MvPolynomial

def inversePairA {R : Type} [CommRing R] (a b t : R) := 1 + (4-a-b)*t^2
def inversePairC {R : Type} [CommRing R] (a b c t : R) :=
  t*(a*t^2-inversePairA a b t)-c*t^4

theorem inversePairCurve {R : Type} [CommRing R] (a b c d t j : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hj : (d-c)*j = 1) (ht : t = (b-a)*j) :
    inversePairC a b c t ^ 2 = t^2 * inversePairA a b t *
      (inversePairA a b t - t^2) * (inversePairA a b t - 3*t^2) := by
  have hs : (d-c)*t = b-a := by rw [ht, mul_left_comm, hj, mul_one]
  have hm : c+d = (a^2+a*b+b^2-4*(a+b)+3)*t := by
    rw [ht]
    calc
      c+d = (c+d)*((d-c)*j) := by rw [hj, mul_one]
      _ = _ := by linear_combination j * hd - j * hc
  unfold inversePairC inversePairA
  linear_combination t^8 * hc +
    (1+(4-a-b)*t^2-a*t^2)*t^4*(t*hm-hs)

variable {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : Chart false →ₐ[ℚ] R) (j e : R)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)

include hj he in
private theorem inversePairValid :
    let t := (q (x false)-p (x false))*j
    aeval ![t^2*e, inversePairC (p (x false)) (q (x false)) (p (y false)) t*e^2]
      (equation true) = 0 := by
  intro t
  let A := inversePairA (p (x false)) (q (x false)) t
  let C := inversePairC (p (x false)) (q (x false)) (p (y false)) t
  have hA : A*e = 1 := he
  have hC : C^2 = t^2*A*(A-t^2)*(A-3*t^2) :=
    inversePairCurve _ _ _ _ t j (finite_relation p) (finite_relation q) hj rfl
  have h : (C*e^2)^2 = t^2*e*(1-t^2*e)*(1-3*(t^2*e)) := by
    calc
      _ = t^2*e*(A*e)*(A*e-t^2*e)*(A*e-3*(t^2*e)) := by
        rw [mul_pow, hC]
        ring
      _ = _ := by rw [hA, mul_one]
  simpa [equation, C] using sub_eq_zero.mpr h

def inversePairEval : Chart true →ₐ[ℚ] R :=
  chartEval true _ _ (inversePairValid p q j e hj he)

def inversePairMorphism :=
  Spec.map (CommRingCat.ofHom (inversePairEval p q j e hj he).toRingHom) ≫ legendreInr

theorem inversePair_den_diag (a : R) : inversePairA a a 0 = 1 := by
  simp [inversePairA]

end Q473.Legendre473
