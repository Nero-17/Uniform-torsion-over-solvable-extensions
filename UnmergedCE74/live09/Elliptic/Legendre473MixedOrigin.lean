import Legendre473ChartPairSecantCover
import Legendre473PairOriginSections

namespace Q473.Legendre473.MixedOrigin
variable {R : Type*} [CommRing R]

def numerator (x y u v : R) : R :=
  x + (3 + x^2 - 8*x)*u + 3*x*u^2 - 2*y*v

def delta (x u : R) : R :=
  -3*x^2 + 8*x - 3 + (x^3 - 3*x)*u

def vertical (x y u v : R) : R :=
  (v - y*u^2)*delta x u + 2*y*((1-u)*(1-3*u) - y*u*v)

def mixedX (x y u v t : R) := numerator x y u v * t^2
def mixedY (x y u v t : R) := vertical x y u v * t^3 - y

theorem secant_horizontal (x y u v : R)
    (h : y^2 = x*(x-1)*(x-3)) (k : v^2 = u*(1-u)*(1-3*u)) :
    u^2 * numerator x y u v =
      (v-y*u^2)^2 - (u^2*(x-4)+u)*(1-x*u)^2 := by
  unfold numerator
  linear_combination -u^4*h - k

theorem secant_vertical (x y u v : R)
    (k : v^2 = u*(1-u)*(1-3*u)) :
    u * vertical x y u v =
      (v-y*u^2)*(x*(1-x*u)^2 - numerator x y u v) := by
  unfold vertical delta numerator
  linear_combination -2*y*k

theorem regular_origin (x y u v t : R) (ht : (1-x*u)*t = 1)
    (hu : u = 0) (hv : v = 0) :
    mixedX x y u v t = x ∧ mixedY x y u v t = y := by
  subst u
  subst v
  simp at ht
  subst t
  unfold mixedX mixedY numerator vertical
  constructor <;> ring

theorem infinity_chart_section {K : Type} [Field K] [Algebra ℚ K]
    (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K) (h : f (x true) = 0) :
    mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) 1 = p.val.1 ∧
    mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) 1 = p.val.2 := by
  apply regular_origin
  · simp [h]
  · exact h
  · rw [infinityEval_unique f h]
    simp [infinityEval]

end Q473.Legendre473.MixedOrigin
