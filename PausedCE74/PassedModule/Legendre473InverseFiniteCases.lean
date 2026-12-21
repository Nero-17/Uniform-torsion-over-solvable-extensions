import Legendre473InversePairField

noncomputable section
namespace Q473.Legendre473
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K]

private theorem inverseOutputRelation (p q : Chart false →ₐ[ℚ] K) (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1) :
    let f := inversePairEval p q j e hj he
    f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)) := by
  intro f
  let t := (q (x false)-p (x false))*j
  let A := inversePairA (p (x false)) (q (x false)) t
  let C := inversePairC (p (x false)) (q (x false)) (p (y false)) t
  have hA : A*e = 1 := he
  have hC : C^2 = t^2*A*(A-t^2)*(A-3*t^2) :=
    inversePairCurve _ _ _ _ t j (finite_relation p) (finite_relation q) hj rfl
  unfold f inversePairEval
  rw [chartEval_x, chartEval_y]
  change (C*e^2)^2 = t^2*e*(1-t^2*e)*(1-3*(t^2*e))
  calc
    _ = t^2*e*(A*e)*(A*e-t^2*e)*(A*e-3*(t^2*e)) := by
      rw [mul_pow,hC]
      ring
    _ = _ := by rw [hA,mul_one]

theorem inverseFiniteCases (p q : Chart false →ₐ[ℚ] K) (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1) :
    let a := p (x false)
    let b := q (x false)
    let c := p (y false)
    let d := q (y false)
    let t := (b-a)*j
    let m := (d-c)/(b-a)
    let u := m^2+4-a-b
    let v := m*(a-u)-c
    let f := inversePairEval p q j e hj he
    (b=a ∧ d = -c ∧ t=0 ∧ e=1 ∧ fieldChart f = fieldPoint (K := K) none) ∨
    (b-a ≠ 0 ∧ t*m=1 ∧ f (x true) ≠ 0 ∧
      ∃ P : FinitePoint K, infinityPoint (f (x true)) (f (y true))
        (inverseOutputRelation p q j e hj he) = some P ∧ P.val = (u,v)) := by
  intro a b c d t m u v f
  change (d-c)*j=1 at hj
  change inversePairA a b t*e=1 at he
  have hdc : d-c ≠ 0 := left_ne_zero_of_mul_eq_one hj
  by_cases h : b=a
  · have hh : (d-c)*(d+c)=0 := by
      have hp : c^2=a*(a-1)*(a-3) := finite_relation p
      have hq : d^2=b*(b-1)*(b-3) := finite_relation q
      rw [show (d-c)*(d+c)=d^2-c^2 by ring,hq,hp,h,sub_self]
    have ht : t=0 := by simp [t,h]
    refine Or.inl ⟨h, ?_, ht, ?_, inversePairFieldPoint p q j e hj he h⟩
    · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_left hdc)
    · simpa [inversePairA,ht] using he
  have hab := sub_ne_zero.mpr h
  have hm : t*m=1 := by
    dsimp [t,m]
    rw [← mul_div_assoc, mul_assoc, mul_comm j (d-c), hj, mul_one, div_self hab]
  have ht : t ≠ 0 := left_ne_zero_of_mul_eq_one hm
  have hE : e ≠ 0 := right_ne_zero_of_mul_eq_one he
  have ha : inversePairA a b t=t^2*u := by
    dsimp [inversePairA,u]
    linear_combination -(t*m+1)*hm
  have hc : inversePairC a b c t=t^4*v := by
    unfold inversePairC
    rw [ha]
    dsimp [v]
    linear_combination -(t^3*(a-u))*hm
  have hx : f (x true)=t^2*e := by
    unfold f inversePairEval
    rw [chartEval_x]
  have hy : f (y true)=inversePairC a b c t*e^2 := by
    unfold f inversePairEval
    rw [chartEval_y]
  have hn : f (x true) ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (pow_ne_zero 2 ht) hE
  refine Or.inr ⟨hab,hm,hn,?_⟩
  unfold infinityPoint
  rw [dif_neg hn]
  refine ⟨_,rfl,Prod.ext ?_ ?_⟩
  · change 1 / f (x true) = u
    apply (div_eq_iff hn).mpr
    rw [hx]
    rw [ha] at he
    linear_combination -he
  · change f (y true) / f (x true)^2 = v
    apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
    rw [hx,hy,hc]
    ring

end Q473.Legendre473

