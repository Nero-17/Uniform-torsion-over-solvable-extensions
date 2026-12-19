import Q473Plus.Effect.TransitionLine
namespace Q473Plus.Effect.Payload.Transitions
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} (a : Transitions U)

theorem localMap_iso (i : J) : IsIso (a.localMap i) := by
  let F := SheafOfModules.toSheaf.{0} (X.ringCatSheaf.over (U i))
  rw [← isIso_iff_of_reflects_iso _ F]
  apply (Sheaf.isLocallyBijective_iff_isIso _).mp
  exact over_unit_bijective (U i) a.raw.presheaf _ (a.localIso i)

def triv (i : J) : SheafOfModules.over a.line (U i) ≅ SheafOfModules.unit _ :=
  have := a.localMap_iso i
  (asIso (a.localMap i)).symm

def embed (V : X.Opens) (s : a.compatible V) : Γ(a.line,V) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    a.raw).app (op V) s

theorem embed_res {V W : X.Opens} (g : W ≤ V) (s : a.compatible V) :
    a.line.presheaf.map (homOfLE g).op (a.embed V s) = a.embed W (a.restrict g s) :=
  (ConcreteCategory.congr_hom (((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).unit.app a.raw).naturality (homOfLE g).op) s).symm

theorem embed_smul {V : X.Opens} (r : Γ(X,V)) (s : a.compatible V) :
    a.embed V (r • s) = r • a.embed V s :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    a.raw).app (op V)).hom.map_smul _ _

theorem frame_eq (i : J) :
    frameOfIso a.line (U i) (a.triv i) = a.embed (U i)
      ((a.coordIso (U i) ⟨i,le_rfl⟩).symm 1) := rfl
end
end Q473Plus.Effect.Payload.Transitions
