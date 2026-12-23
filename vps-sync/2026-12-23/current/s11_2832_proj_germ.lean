import s11_2832_aux_dominant

namespace Q473.Dominant2832
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

private theorem specIsoAtEq (Y : Scheme.{u}) {x y : Y} (h : x = y) :
    IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq h)) := by
  subst y
  rw [Y.presheaf.stalkSpecializes_refl]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem open_pull_iso (f : X ⟶ Y) [IsDominant f] [IsOpenImmersion f] :
    IsIso (pull f) := by
  letI := specIsoAtEq Y (generic_image f)
  unfold pull
  infer_instance

variable {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)

theorem affine_dominant : IsDominant hU.fromSpec := by
  rw [isDominant_iff, DenseRange, hU.range_fromSpec]
  exact U.isOpen.dense (by simpa using ‹Nonempty U›)

set_option backward.isDefEq.respectTransparency false in
theorem affine_pull_equiv (π : X ⟶ Spec (CommRingCat.of k)) :
    letI := affine_dominant hU
    letI := scalars π
    letI := scalars (hU.fromSpec ≫ π)
    ∃ e : X.functionField ≃ₐ[k] (Spec Γ(X,U)).functionField,
      (∀ z, e z = pull hU.fromSpec z) ∧
      ∀ a : Γ(X,U), e (X.germToFunctionField U a) =
        (Spec Γ(X,U)).germToFunctionField ⊤ ((Scheme.ΓSpecIso Γ(X,U)).inv a) := by
  letI := affine_dominant hU
  letI := scalars π
  letI := scalars (hU.fromSpec ≫ π)
  letI := open_pull_iso hU.fromSpec
  have top : X.germToFunctionField ⊤ ≫ pull hU.fromSpec =
      hU.fromSpec.appTop ≫ (Spec Γ(X,U)).germToFunctionField ⊤ := by
    letI := preimage_nonempty hU.fromSpec ⊤
    exact pull_germ hU.fromSpec ⊤
  have base : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appTop ≫
      X.germToFunctionField ⊤ ≫ pull hU.fromSpec =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (hU.fromSpec ≫ π).appTop ≫
        (Spec Γ(X,U)).germToFunctionField ⊤ := by
    rw [top, Scheme.Hom.comp_appTop, Category.assoc]
  let g : X.functionField →ₐ[k] (Spec Γ(X,U)).functionField :=
    { (pull hU.fromSpec).hom with
      commutes' := fun a =>
        congrArg (fun m : CommRingCat.of k ⟶ (Spec Γ(X,U)).functionField => m.hom a) base }
  have bij : Function.Bijective g := ConcreteCategory.bijective_of_isIso (pull hU.fromSpec)
  refine ⟨AlgEquiv.ofBijective g bij, fun _ => rfl, ?_⟩
  intro a
  letI := preimage_nonempty hU.fromSpec U
  have hg : X.germToFunctionField U ≫ pull hU.fromSpec =
      (Scheme.ΓSpecIso Γ(X,U)).inv ≫ (Spec Γ(X,U)).germToFunctionField ⊤ := by
    rw [pull_germ hU.fromSpec U, hU.fromSpec_app_self, Category.assoc]
    unfold Scheme.germToFunctionField
    rw [(Spec Γ(X,U)).presheaf.germ_res]
  exact congrArg (fun m : Γ(X,U) ⟶ (Spec Γ(X,U)).functionField => m.hom a) hg

end
end Q473.Dominant2832
