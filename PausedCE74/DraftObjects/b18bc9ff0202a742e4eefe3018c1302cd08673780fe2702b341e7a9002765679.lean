import Cartier473Hyperplane

namespace Cartier473

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The chart map may include restriction to a smaller affine open. -/
theorem chart_power_of_ambient_sup (q : A →+* B) (J K H : Ideal A)
    (n : ℕ) (kill : J ≤ RingHom.ker q) (eqn : K ^ n ⊔ J = H ⊔ J) :
    (Ideal.map q K) ^ n = Ideal.map q H := by
  have zero : Ideal.map q J = ⊥ := by
    apply le_bot_iff.mp
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change q x ∈ (⊥ : Ideal B)
    exact Ideal.mem_bot.mpr (kill hx)
  have e := congrArg (Ideal.map q) eqn
  simpa only [Ideal.map_sup, zero, sup_bot_eq, Ideal.map_pow] using e

/-- On the quotient chart the hyperplane has equation given by the residue of h. -/
theorem chart_quotient_hyperplane (J K : Ideal A) (h : A) (N : ℕ)
    (eqn : K ^ (2 * N) ⊔ J = Ideal.span {h} ⊔ J) :
    (Ideal.map (Ideal.Quotient.mk J) K) ^ (2 * N) =
      Ideal.span {Ideal.Quotient.mk J h} := by
  have kill : J ≤ RingHom.ker (Ideal.Quotient.mk J) := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [chart_power_of_ambient_sup (Ideal.Quotient.mk J) J K (Ideal.span {h})
    (2 * N) kill eqn, Ideal.map_span, Set.image_singleton]

end Cartier473
