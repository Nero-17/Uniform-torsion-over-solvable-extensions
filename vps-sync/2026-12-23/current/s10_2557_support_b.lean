import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.Sections
noncomputable section
universe u

variable {X B : Scheme.{u}} {K : Type u} [Field K]

theorem global_left_exact (i : B ⟶ X) (M : B.Modules)
    {P Q : X.Modules} (f : P ⟶ Q) (g : Q ⟶ (pushforward i).obj M)
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact) :
    Function.Injective (f.app ⊤) ∧ Function.Exact (f.app ⊤) (g.app ⊤) := by
  let F := toPresheaf X ⋙ (CategoryTheory.evaluation _ Ab).obj (Opposite.op (⊤ : X.Opens))
  haveI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  haveI : PreservesLimitsOfSize.{0,0} (toPresheaf X) :=
    preservesSmallestLimits_of_preservesLimits (toPresheaf X)
  haveI : PreservesLimitsOfSize.{0,0}
      ((CategoryTheory.evaluation _ Ab).obj (Opposite.op (⊤ : X.Opens))) :=
    preservesSmallestLimits_of_preservesLimits
      ((CategoryTheory.evaluation _ Ab).obj (Opposite.op (⊤ : X.Opens)))
  haveI : PreservesLimitsOfShape WalkingParallelPair F := by
    unfold F
    exact comp_preservesLimitsOfShape _ _
  let S := ShortComplex.mk f g w
  haveI : Mono S.f := h.mono_f
  have hs : S.Exact := h.exact
  constructor
  · exact (AddCommGrpCat.mono_iff_injective (F.map S.f)).mp (mono_of_isLimit_fork (KernelFork.mapIsLimit _ hs.fIsKernel F))
  · exact (S.map F).ab_exact_iff_function_exact.mp
      (hs.map_of_mono_of_preservesKernel F h.mono_f (by infer_instance))

def pushforwardTop (i : B ⟶ X) (M : B.Modules) (κ : K →+* Γ(X, ⊤)) :
    letI : Module K Γ((pushforward i).obj M, ⊤) := Module.compHom _ κ
    letI : Module K Γ(M, ⊤) := Module.compHom _ (i.appTop.hom.comp κ)
    Γ((pushforward i).obj M, ⊤) ≃ₗ[K] Γ(M, ⊤) := by
  letI : Module K Γ((pushforward i).obj M, ⊤) := Module.compHom _ κ
  letI : Module K Γ(M, ⊤) := Module.compHom _ (i.appTop.hom.comp κ)
  exact { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }

theorem restriction_commutes (i : B ⟶ X) (M : B.Modules) (κ : K →+* Γ(X, ⊤))
    {Q : X.Modules} (g : Q ⟶ (pushforward i).obj M) (x : Γ(Q, ⊤)) :
    (pushforwardTop i M κ) (g.app ⊤ x) = (show Γ(M, ⊤) from g.app ⊤ x) := rfl

end
end Q473.CE74.Sections
#print axioms Q473.CE74.Sections.global_left_exact
#print axioms Q473.CE74.Sections.pushforwardTop
#print axioms Q473.CE74.Sections.restriction_commutes
