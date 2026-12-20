import Legendre473SmoothLift
import Legendre473SmoothBezout

namespace Q473.Legendre473

theorem chart_smooth (b : Bool) : Algebra.Smooth ℚ (Chart b) :=
  _root_.Legendre473.smooth_of_bezout (equation b) (equation_bezout b)

end Q473.Legendre473
