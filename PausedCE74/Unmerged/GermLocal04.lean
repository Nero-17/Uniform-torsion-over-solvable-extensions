import ChartColon

namespace Cartier473

/-- Transport the colon test to the ring of the chosen affine chart. -/
theorem germ_local04 {R S : Type*} [CommRing R] [CommRing S]
    (J : Ideal R) (h : R) (e : (R ⧸ J) ≃+* S)
    (hc : {x : R | h * x ∈ J} = (J : Set R)) :
    Function.Injective (fun t : S => e (Ideal.Quotient.mk J h) * t) := by
  intro x y he
  change e (Ideal.Quotient.mk J h) * x = e (Ideal.Quotient.mk J h) * y at he
  apply e.symm.injective
  apply (chart_colon_eq_iff_injective J h).mp hc
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm he

end Cartier473
