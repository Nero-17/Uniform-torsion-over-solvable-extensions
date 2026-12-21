import Legendre473MixedOrigin

namespace Q473.Legendre473.MixedOrigin
variable {R : Type*} [CommRing R]

private theorem mixedPoly (A B C D P Q y v : R) (h : y^2=P) (k : v^2=Q)
    (e : B^2*Q+C^2*P=A^3+12*A*P*Q-4*D^2*(A^2+4*P*Q)+3*D^4*A)
    (f : 2*B*C= -6*A^2-8*P*Q+16*D^2*A-6*D^4) :
    (B*v+C*y)^2=(A-2*y*v)^3-4*D^2*(A-2*y*v)^2+3*D^4*(A-2*y*v) := by
  have hz : (y*v)^2=P*Q := by rw [mul_pow,h,k]
  linear_combination C^2*h + B^2*k + e + y*v*f + (8*y*v-12*A+16*D^2)*hz

private theorem mixedNorm (N V y D t : R) (ht : D*t=1)
    (hw : (V-y*D^3)^2=N^3-4*D^2*N^2+3*D^4*N) :
    (V*t^3-y)^2=(N*t^2)*(N*t^2-1)*(N*t^2-3) := by
  have he : V*t^3-y=(V-y*D^3)*t^3 := by
    rw [sub_mul, mul_assoc y, ← mul_pow, ht, one_pow, mul_one]
  rw [he, mul_pow, hw]
  calc
    _ = (N*t^2)^3-4*(D*t)^2*(N*t^2)^2+3*(D*t)^4*(N*t^2) := by ring
    _ = _ := by rw [ht]; ring

set_option maxHeartbeats 1600000 in
theorem mixed_equation (x y u v t : R)
    (h : y^2 = x*(x-1)*(x-3)) (k : v^2 = u*(1-u)*(1-3*u))
    (ht : (1-x*u)*t = 1) :
    mixedY x y u v t ^ 2 =
      mixedX x y u v t * (mixedX x y u v t - 1) * (mixedX x y u v t - 3) := by
  apply mixedNorm (numerator x y u v) (vertical x y u v) y (1-x*u) t ht
  have hw : vertical x y u v - y*(1-x*u)^3 =
      (delta x u - 2*(x*(x-1)*(x-3))*u)*v +
      (-u^2*delta x u + 2*(1-u)*(1-3*u) - (1-x*u)^3)*y := by
    unfold vertical
    linear_combination -2*u*v*h
  rw [hw]
  unfold numerator
  refine mixedPoly _ _ _ _ _ _ _ _ h k ?_ ?_ <;> unfold delta <;> ring

end Q473.Legendre473.MixedOrigin
