import Mathlib

namespace Q473Plus.CE74.D09

variable {R : Type*} [Ring R]

/-- A right-linear map extended to R by precomposition with left multiplication
by e is exactly left multiplication by an element of fRe. -/
theorem integralHom (e f : R) (he : e * e = e) (T : R → R) :
    ((∀ x y, T (x * y) = T x * y) ∧ (∀ x, T (e * x) = T x) ∧
      (∀ x, f * T x = T x)) ↔
    ∃! a : R, f * a = a ∧ a * e = a ∧ ∀ x, T x = a * x := by
  constructor
  · rintro ⟨lin, src, dst⟩
    refine ⟨T e, ⟨dst e, (lin e e).symm.trans (congrArg T he),
      fun x => (src x).symm.trans (lin e x)⟩, ?_⟩
    rintro a ⟨_, ae, hx⟩
    exact ((hx e).trans ae).symm
  · rintro ⟨a, ⟨fa, ae, hx⟩, _⟩
    exact ⟨fun x y => by rw [hx, hx x, mul_assoc],
      fun x => by rw [hx, hx x, ← mul_assoc, ae],
      fun x => by rw [hx, ← mul_assoc, fa]⟩

/-- In the rational endomorphism ring, mutually inverse corner elements
identify the two projected right ideals. -/
def rationalIso (e f a b : R) (fa : f * a = a) (eb : e * b = b)
    (ba : b * a = e) (ab : a * b = f) :
    {x : R // e * x = x} ≃ {y : R // f * y = y} where
  toFun x := ⟨a * x.val, by rw [← mul_assoc, fa]⟩
  invFun y := ⟨b * y.val, by rw [← mul_assoc, eb]⟩
  left_inv x := Subtype.ext (show b * (a * x.val) = x.val by
    rw [← mul_assoc, ba, x.property])
  right_inv y := Subtype.ext (show a * (b * y.val) = y.val by
    rw [← mul_assoc, ab, y.property])

end Q473Plus.CE74.D09
