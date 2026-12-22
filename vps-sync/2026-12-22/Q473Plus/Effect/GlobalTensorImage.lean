import Mathlib
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Limits
variable {X : Scheme.{0}} (M : X.Modules)

noncomputable def topToSections (s : Γ(M,⊤)) : M.sections := by
  refine ⟨fun U => M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s, ?_⟩
  intro U V f
  change M.presheaf.map f (M.presheaf.map _ s) = M.presheaf.map _ s
  rw [← Functor.map_comp_apply]
  rfl

theorem topToSections_top (s : Γ(M,⊤)) : (topToSections M s).val (.op ⊤) = s := by
  change M.presheaf.map (𝟙 _) s = s
  simp

private theorem sheaf_factor {C : Type 1} [Category.{0} C] [Abelian C] {P Q : C} (f : P ⟶ Q) : 
    ∃ (N : C) (i : N ⟶ Q) (p : P ⟶ N), Mono i ∧ Epi p ∧ p ≫ i = f :=
  ⟨Abelian.image f, Abelian.image.ι f, Abelian.factorThruImage f, inferInstance, inferInstance, Abelian.image.fac f⟩

theorem global_tensor_image {I : Type} [Finite I] (w : I → Γ(M,⊤)) :
    ∃ (N : X.Modules) (j : N ⟶ M) (s : I → N.sections),
      Mono j ∧ Epi (N.freeHomEquiv.symm s) ∧
      ∀ i, Scheme.Modules.Hom.app j ⊤ ((s i).val (.op ⊤)) = w i := by

  let f : (SheafOfModules.free I : X.Modules) ⟶ M := M.freeHomEquiv.symm (fun i => topToSections M (w i))
  obtain ⟨N,j,p,mono,epi,fac⟩ := @sheaf_factor X.Modules _ (inferInstance : Abelian X.Modules) _ _ f
  let s := N.freeHomEquiv p
  refine ⟨N,j,s,mono,?_,?_⟩
  · unfold s
    erw [Equiv.symm_apply_apply]
    exact epi
  · intro i
    have eq : SheafOfModules.sectionsMap j (s i) = topToSections M (w i) := by
      unfold s
      erw [← SheafOfModules.freeHomEquiv_comp_apply, fac]
      exact congrFun (M.freeHomEquiv.apply_symm_apply _) i
    exact (congrArg (fun t : M.sections => t.val (.op ⊤)) eq).trans (topToSections_top M _)
end Q473Plus.Effect.Degree
