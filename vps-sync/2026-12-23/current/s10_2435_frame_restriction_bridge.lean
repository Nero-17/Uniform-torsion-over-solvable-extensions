import Mathlib
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace Q473.CE74.Restricted2435
universe u
variable {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
  {N : SheafOfModules.{u} X.ringCatSheaf}

abbrev sec (N : SheafOfModules.{u} X.ringCatSheaf) (V : X.Opens) := N.val.obj (op V)

def res (N : SheafOfModules.{u} X.ringCatSheaf) {V W : X.Opens} (h : W ≤ V)
    (x : sec N V) : sec N W := N.val.map (homOfLE h).op x

structure Trivializations (U : I → X.Opens) (N : SheafOfModules.{u} X.ringCatSheaf) where
  cover : iSup U = ⊤
  iso : ∀ i, N.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i))

variable (F : Trivializations U N)

set_option backward.isDefEq.respectTransparency false in
def linearCoeff (F : Trivializations U N) (i : I) (V : X.Opens) (a : V ≤ U i) :
    sec N V ≃ₗ[X.ringCatSheaf.obj.obj (op V)] (X.ringCatSheaf.obj.obj (op V)) :=
  ((SheafOfModules.evaluation (X.ringCatSheaf.over (U i))
    (op (Over.mk (homOfLE a)))).mapIso (F.iso i)).toLinearEquiv

def coeff (F : Trivializations U N) (i : I) (V : X.Opens) (a : V ≤ U i) : sec N V ≃ Γ(X, V) :=
  (linearCoeff F i V a).toEquiv

set_option backward.isDefEq.respectTransparency false in
theorem nat (i : I) (V W : X.Opens) (a : V ≤ U i) (b : W ≤ V) (x : sec N V) :
    X.presheaf.map (homOfLE b).op (coeff F i V a x) =
      coeff F i W (b.trans a) (res N b x) := by
  let f : Over.mk (homOfLE (b.trans a)) ⟶ Over.mk (homOfLE a) :=
    Over.homMk (homOfLE b) (Subsingleton.elim _ _)
  exact (PresheafOfModules.naturality_apply (F.iso i).hom.val f.op x).symm

theorem restriction_eq (V D : X.Opens) :
    res N (inf_le_left : V ⊓ D ≤ V) =
      (fun x : sec N V => N.val.map (homOfLE (inf_le_left : V ⊓ D ≤ V)).op x) := rfl

theorem dense_chart (i : I) (V D : X.Opens) (a : V ≤ U i) (x : sec N V) :
    X.presheaf.map (homOfLE (inf_le_left : V ⊓ D ≤ V)).op (coeff F i V a x) =
      coeff F i (V ⊓ D) (inf_le_left.trans a)
        (N.val.map (homOfLE (inf_le_left : V ⊓ D ≤ V)).op x) :=
  nat F i V (V ⊓ D) a inf_le_left x

end Q473.CE74.Restricted2435
