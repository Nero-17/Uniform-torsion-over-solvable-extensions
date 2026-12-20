import Mathlib

namespace Q473Plus.Cad

variable {I F H : Type*} [Field F] [Algebra ℂ F]
  [AddCommGroup H] [Module ℂ H]
  (R : I → Subalgebra ℂ F) (q : ∀ j, R j) (a : ∀ j, H →ₗ[ℂ] R j)

noncomputable def vol473_restriction :
    H →ₗ[ℂ] (∀ j, (R j) ⧸ Ideal.span ({q j} : Set (R j))) :=
  LinearMap.pi fun j =>
    (Ideal.Quotient.mkₐ ℂ (Ideal.span ({q j} : Set (R j)))).toLinearMap.comp (a j)

noncomputable def vol473_restrictRange :
    H →ₗ[ℂ] LinearMap.range (vol473_restriction R q a) :=
  (vol473_restriction R q a).rangeRestrict

theorem vol473_restriction_finite [FiniteDimensional ℂ H] :
    FiniteDimensional ℂ (LinearMap.range (vol473_restriction R q a)) :=
  inferInstance

theorem vol473_restriction_kernel (u : LinearMap.ker (vol473_restrictRange R q a))
    (j : I) :
    Ideal.Quotient.mk (Ideal.span {q j}) (a j u.val) = 0 := by
  have h : vol473_restrictRange R q a u.val = 0 := LinearMap.mem_ker.mp u.property
  exact congrFun (congrArg Subtype.val h) j

theorem vol473_restriction_ker_iff (u : H) :
    u ∈ LinearMap.ker (vol473_restrictRange R q a) ↔
      ∀ j, Ideal.Quotient.mk (Ideal.span {q j}) (a j u) = 0 := by
  constructor
  · exact fun hu => vol473_restriction_kernel R q a ⟨u, hu⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext j
    exact h j

end Q473Plus.Cad
