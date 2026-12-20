import Legendre473AddHomogeneous

namespace Q473.Legendre473
open Q473.Variety.Legendre473

variable {R : Type*} [CommRing R]

structure SecantDomain (p q : WeightedPoint R) where
  leftInv : R
  rightInv : R
  diffInv : R
  left_eq : p.b * leftInv = 1
  right_eq : q.b * rightInv = 1
  diff_eq : (q.a * rightInv - p.a * leftInv) * diffInv = 1

def weightedSecant (p q : WeightedPoint R) (h : SecantDomain p q) : WeightedPoint R :=
  let x := p.a * h.leftInv
  let y := p.c * h.leftInv ^ 2
  let z := q.a * h.rightInv
  let w := q.c * h.rightInv ^ 2
  let m := (w-y) * h.diffInv
  let a := m^2 + 4 - x - z
  WeightedPoint.ofFinite a (m*(x-a)-y)
    (secant_on_curve (p.normalize _ h.left_eq) (q.normalize _ h.right_eq)
      (m := m) (by
        change w-y = (w-y)*h.diffInv*(z-x)
        have he : (z-x)*h.diffInv = 1 := h.diff_eq
        rw [mul_assoc, mul_comm h.diffInv, he, mul_one])
      ⟨⟨_, h.diffInv, h.diff_eq, (mul_comm _ _).trans h.diff_eq⟩, rfl⟩)

def weightedAdd (p q : WeightedPoint R) (k l : RootOrder R)
    (h : SecantDomain (p.translate k) (q.translate l)) : WeightedPoint R :=
  ((weightedSecant (p.translate k) (q.translate l) h).translate k).translate l

theorem weightedAdd_coprime (p q : WeightedPoint R) (k l : RootOrder R)
    (h : SecantDomain (p.translate k) (q.translate l)) :
    IsCoprime (weightedAdd p q k l h).a (weightedAdd p q k l h).b := by
  unfold weightedAdd
  apply WeightedPoint.translate_coprime
  apply WeightedPoint.translate_coprime
  exact ⟨0, 1, by rw [zero_mul, zero_add, one_mul]; rfl⟩

end Q473.Legendre473
