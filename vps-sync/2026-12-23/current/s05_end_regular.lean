import Mathlib

namespace Q473.EndRegular

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M]

/-- Split the surjection onto the image, then extend the section along
the inclusion of the image. Both splittings use semisimplicity of M. -/
theorem end_regular (f : Module.End R M) :
    ∃ g : Module.End R M, f * g * f = f := by
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property
    f.rangeRestrict f.surjective_rangeRestrict
    (LinearMap.id : LinearMap.range f →ₗ[R] LinearMap.range f)
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property
    (LinearMap.range f).subtype (LinearMap.range f).subtype_injective s
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have h₁ : g (f x) = s (f.rangeRestrict x) :=
    LinearMap.congr_fun hg (f.rangeRestrict x)
  have h₂ : f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x :=
    LinearMap.congr_fun hs (f.rangeRestrict x)
  change f (g (f x)) = f x
  rw [h₁]
  exact congrArg Subtype.val h₂

theorem regular_of_equiv {A : Type*} [Ring A]
    (e : A ≃+* Module.End R M) (a : A) :
    ∃ b : A, a * b * a = a := by
  obtain ⟨g, hg⟩ := end_regular (e a)
  refine ⟨e.symm g, e.injective ?_⟩
  rw [map_mul, map_mul, e.apply_symm_apply, hg]

end Q473.EndRegular

#print axioms Q473.EndRegular.end_regular
#print axioms Q473.EndRegular.regular_of_equiv
