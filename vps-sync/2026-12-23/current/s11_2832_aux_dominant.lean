import Mathlib

namespace Q473.Dominant2832
open CategoryTheory AlgebraicGeometry
noncomputable section

universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The structure morphism determines the scalar action at the generic point. -/
def scalars (π : X ⟶ Spec (CommRingCat.of k)) : Algebra k X.functionField :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appTop ≫
    X.germToFunctionField ⊤).hom.toAlgebra

variable (f : X ⟶ Y) [IsDominant f]

theorem generic_image : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

theorem preimage_nonempty (U : Y.Opens) [Nonempty U] : Nonempty (f ⁻¹ᵁ U) := by
  refine ⟨⟨genericPoint X, ?_⟩⟩
  change f (genericPoint X) ∈ U
  rw [generic_image f]
  exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

def pull : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (generic_image f)) ≫
    f.stalkMap (genericPoint X)

set_option backward.isDefEq.respectTransparency false in
theorem pull_germ (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    Y.germToFunctionField U ≫ pull f =
      f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  unfold pull Scheme.germToFunctionField
  rw [Y.presheaf.germ_stalkSpecializes_assoc, f.germ_stalkMap]

set_option backward.isDefEq.respectTransparency false in
theorem dominant_embedding (πX : X ⟶ Spec (CommRingCat.of k))
    (πY : Y ⟶ Spec (CommRingCat.of k)) (hOver : f ≫ πY = πX) :
    letI := scalars πX
    letI := scalars πY
    ∃ e : Y.functionField →ₐ[k] X.functionField, Function.Injective e ∧
      ∀ (U : Y.Opens) [Nonempty U],
        letI := preimage_nonempty f U
        ∀ a : Γ(Y,U), e (Y.germToFunctionField U a) =
          X.germToFunctionField (f ⁻¹ᵁ U) (f.app U a) := by
  letI := scalars πX
  letI := scalars πY
  have top : Y.germToFunctionField ⊤ ≫ pull f = f.appTop ≫ X.germToFunctionField ⊤ := by
    letI := preimage_nonempty f ⊤
    exact pull_germ f ⊤
  have base : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ πY.appTop ≫
      Y.germToFunctionField ⊤ ≫ pull f =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ πX.appTop ≫ X.germToFunctionField ⊤ := by
    rw [top, ← hOver, Scheme.Hom.comp_appTop, Category.assoc]
  let e : Y.functionField →ₐ[k] X.functionField :=
    { (pull f).hom with
      commutes' := fun a =>
        congrArg (fun g : CommRingCat.of k ⟶ X.functionField => g.hom a) base }
  refine ⟨e, e.injective, ?_⟩
  intro U hU
  letI := preimage_nonempty f U
  intro a
  exact congrArg (fun g : Γ(Y,U) ⟶ X.functionField => g.hom a) (pull_germ f U)

end
end Q473.Dominant2832
