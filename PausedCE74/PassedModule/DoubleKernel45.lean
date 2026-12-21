import Mathlib

namespace Cartier473

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem chart_kernel_of_injective_descent45
    (J : Ideal A) (f : A →+* B) (h : J ≤ RingHom.ker f)
    (inj : Function.Injective (Ideal.Quotient.lift J f h)) :
    J = RingHom.ker f := by
  refine le_antisymm h ?_
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply inj
  rw [map_zero]
  exact (RingHom.mem_ker.mp hx)

theorem chart_double_kernel45
    (J K : Ideal A) (f : A →+* B) (g : B →+* C)
    (hJ : J ≤ RingHom.ker f) (hK : K ≤ RingHom.ker (g.comp f))
    (injJ : Function.Injective (Ideal.Quotient.lift J f hJ))
    (injK : Function.Injective (Ideal.Quotient.lift K (g.comp f) hK)) :
    J = RingHom.ker f ∧ K = RingHom.ker (g.comp f) ∧ J ≤ K := by
  have e := chart_kernel_of_injective_descent45 K (g.comp f) hK injK
  refine ⟨chart_kernel_of_injective_descent45 J f hJ injJ, e, ?_⟩
  rw [e]
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (hJ hx), map_zero]

end Cartier473
