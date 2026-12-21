import Legendre473InverseFiniteCases

namespace Q473.Legendre473

variable {K : Type} [Field K] [Algebra ℚ K]

theorem inverseSecantRead (p q : Chart false →ₐ[ℚ] K) (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)
    (hab : q (x false)-p (x false) ≠ 0) :
    let f := inversePairEval p q j e hj he
    let m := (q (y false)-p (y false))/(q (x false)-p (x false))
    let u := m^2+4-p (x false)-q (x false)
    let v := m*(p (x false)-u)-p (y false)
    f (x true) ≠ 0 ∧
    1 / f (x true) = u ∧ f (y true) / f (x true)^2 = v ∧
    v^2 = u^3-4*u^2+3*u := by
  intro f m u v
  rcases inverseFiniteCases p q j e hj he with h | h
  · exact (hab (sub_eq_zero.mpr h.1)).elim
  · obtain ⟨_,_,hn,P,hP,hval⟩ := h
    change f (x true) ≠ 0 at hn
    change P.val = (u,v) at hval
    have hcurve := P.property
    rw [hval] at hcurve
    unfold infinityPoint at hP
    rw [dif_neg hn] at hP
    have heq := congrArg Subtype.val (Option.some.inj hP)
    rw [hval] at heq
    exact ⟨hn,congrArg Prod.fst heq,congrArg Prod.snd heq,hcurve⟩

end Q473.Legendre473
