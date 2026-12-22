import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem generatedSubsheaf {X : Scheme.{0}} (N : X.Modules) {I : Type}
    (s : I → N.sections) (epi : Epi (N.freeHomEquiv.symm s))
    (P : SheafOfModules.Submodule N) (mem : ∀ i V, (s i).val V ∈ P.obj V) :
    ∀ V, ∀ t : N.val.obj V, t ∈ P.obj V := by
  let lift : I → P.toSheafOfModules.sections := fun i =>
    PresheafOfModules.sectionsMk (fun V => ⟨(s i).val V, mem i V⟩)
      (by intro U V f; apply Subtype.ext; exact (s i).property f)
  have fac : P.toSheafOfModules.freeHomEquiv.symm lift ≫ P.ι = N.freeHomEquiv.symm s := by
    rw [SheafOfModules.freeHomEquiv_symm_comp]
    rfl
  haveI : Epi P.ι := epi_of_epi_fac fac
  haveI : IsIso P.ι := isIso_of_mono_of_epi P.ι
  intro V t
  let u : P.obj V := (inv P.ι).val.app V t
  have eq : u.val = t := by
    have h := IsIso.inv_hom_id P.ι
    exact congrArg (fun f : N ⟶ N => f.val.app V t) h
  rw [← eq]
  exact u.property

end Q473Plus.Effect.Degree

