import Mathlib
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace Q473.CE74.Linear2435
universe u
variable {X : Scheme.{u}} [IsIntegral X] {K : Type u} [Field K]
  (k : K →+* Γ(X, ⊤)) (N : SheafOfModules.{u} X.ringCatSheaf)
  (V W : X.Opens) (h : W ≤ V) [Nonempty W]

abbrev onOpen : K →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom.comp k

abbrev sectionAction : Module K (N.val.obj (op V)) :=
  Module.compHom _ (onOpen k V)

abbrev genericAlgebra : Algebra K X.functionField :=
  ((X.germToFunctionField W).hom.comp
    ((X.presheaf.map (homOfLE h).op).hom.comp (onOpen k V))).toAlgebra

variable (e : N.val.obj (op W) ≃ₗ[Γ(X, W)] Γ(X, W))

def coefficient (frame : N.val.obj (op W) ≃ₗ[Γ(X, W)] Γ(X, W)) :
    letI := sectionAction k N V
    letI := genericAlgebra k V W h
    N.val.obj (op V) →ₗ[K] X.functionField := by
  letI := sectionAction k N V
  letI := genericAlgebra k V W h
  let r : N.val.obj (op V) → N.val.obj (op W) :=
    fun x => N.val.map (homOfLE h).op x
  let s : Γ(X, V) →+* Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom
  let g : Γ(X, W) →+* X.functionField := (X.germToFunctionField W).hom
  have add (x y : N.val.obj (op V)) : r (x + y) = r x + r y :=
    map_add (N.val.map (homOfLE h).op).hom x y
  have smul (a : Γ(X, V)) (x : N.val.obj (op V)) :
      r (a • x) = s a • r x := by
    dsimp only [r]
    rw [N.val.map_smul] <;> rfl
  refine { toFun := fun x => g (frame (r x))
           map_add' := fun x y => by rw [add, frame.map_add, g.map_add]
           map_smul' := ?_ }
  intro a x
  change g (frame (r (onOpen k V a • x))) = a • g (frame (r x))
  rw [smul, frame.map_smul, smul_eq_mul, g.map_mul, Algebra.smul_def] <;> rfl

theorem coefficient_apply (x : N.val.obj (op V)) :
    letI := sectionAction k N V
    letI := genericAlgebra k V W h
    coefficient k N V W h e x =
      X.germToFunctionField W (e (N.val.map (homOfLE h).op x)) := by
  rfl

#print axioms coefficient_apply
end Q473.CE74.Linear2435
