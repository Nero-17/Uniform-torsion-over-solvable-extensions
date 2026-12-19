import Q473Plus.Effect.CompatibleRes
namespace Q473Plus.Effect.Payload.Transitions
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} (a : Transitions U)

def raw : PresheafOfModulesOfCommRing X.presheaf where
  obj V := ModuleCat.of Γ(X,V.unop) (a.compatible V.unop)
  map {V W} g := ModuleCat.semilinearMapAddEquiv _ _ _ (a.restrict g.unop.le)
  map_id V := by
    ext s
    exact a.restrict_self s
  map_comp g k := by
    ext s
    exact a.restrict_comp g.unop.le k.unop.le s

def line : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj a.raw

def localIso (i : J) :
    (Over.forget (U i)).op ⋙ a.raw.presheaf ≅
      (SheafOfModules.unit (X.ringCatSheaf.over (U i))).val.presheaf :=
  NatIso.ofComponents (fun V =>
    (a.coordIso V.unop.left ⟨i,V.unop.hom.le⟩).toAddEquiv.toAddCommGrpIso) (by
      intro V W g
      ext s
      exact a.restrict_apply g.unop.left.le s ⟨i,V.unop.hom.le⟩)

def localMap (i : J) : SheafOfModules.unit (X.ringCatSheaf.over (U i)) ⟶
    SheafOfModules.over a.line (U i) where
  val := PresheafOfModules.homMk
    ((a.localIso i).inv ≫ Functor.whiskerLeft (Over.forget (U i)).op
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) a.raw.presheaf)) (by
      intro V r s
      let q := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        a.raw).app (op V.unop.left)
      let c := (a.coordIso V.unop.left ⟨i,V.unop.hom.le⟩).symm
      let d : Γ(X,V.unop.left) := r
      let t : Γ(X,V.unop.left) := s
      have E := q.hom.map_smul d (c t)
      have w : q (c (d • t)) = d • (q (c t) : Γ(a.line,V.unop.left)) := by
        rw [map_smul]
        exact E
      exact w)
end
end Q473Plus.Effect.Payload.Transitions
