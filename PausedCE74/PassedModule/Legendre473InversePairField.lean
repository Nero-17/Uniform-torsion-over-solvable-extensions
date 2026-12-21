import Legendre473InvPairLocal
import Legendre473BaseEquiv

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [Algebra ℚ K]
    (p q : Chart false →ₐ[ℚ] K)

theorem inversePairFieldPoint (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)
    (hx : q (x false) = p (x false)) :
    fieldChart (inversePairEval p q j e hj he) = fieldPoint (K := K) none := by
  have h := invPairAtInverse p q j e hj he hx
  rw [infinityEval_unique _ h.1]
  rfl

theorem inversePairSpecAtNeg [CharZero K]
    (hx : q (x false) = p (x false))
    (hy : q (y false) = -p (y false))
    (hn : p (y false) ≠ 0) :
    ∃ (j e : K) (hj : (q (y false)-p (y false))*j = 1)
      (he : inversePairA (p (x false)) (q (x false))
        ((q (x false)-p (x false))*j)*e = 1),
      inversePairMorphism p q j e hj he = (fieldPoint (K := K) none).left := by
  have hne : q (y false)-p (y false) ≠ 0 := by
    rw [hy, show -p (y false)-p (y false) = (-2:K)*p (y false) by ring]
    exact mul_ne_zero (by norm_num) hn
  let j := (q (y false)-p (y false))⁻¹
  have hj : (q (y false)-p (y false))*j = 1 := mul_inv_cancel₀ hne
  have he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*1 = 1 := by simp [hx, inversePairA]
  refine ⟨j, 1, hj, he, ?_⟩
  exact congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left)
    (inversePairFieldPoint p q j 1 hj he hx)

end Q473.Legendre473
