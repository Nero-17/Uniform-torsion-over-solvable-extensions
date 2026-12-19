import Q473Plus.Effect.ChartReturn
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {L : Type} [Field L] (M : X.Modules)
  (x : Spec (CommRingCat.of L) ⟶ X)

abbrev atPoint := (Γ((Scheme.Modules.pullback x).obj M, ⊤) : Type)

scoped instance atPointModule : Module L (atPoint M x) :=
  Module.compHom _ ((Scheme.ΓSpecIso (.of L)).inv ≫
    (Spec (CommRingCat.of L)).presheaf.map (𝟙 ⊤).op).hom

def pullSection {U : X.Opens} (s : Γ(M,U)) :
    Γ((Scheme.Modules.pullback x).obj M, x ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction x).unit.app M).app U s

def fibreValue {U : X.Opens} (s : Γ(M,U)) (h : ⊤ ≤ x ⁻¹ᵁ U) : atPoint M x :=
  ((Scheme.Modules.pullback x).obj M).presheaf.map (homOfLE h).op (pullSection M x s)

def scalarValue {U : X.Opens} (r : Γ(X,U)) (h : ⊤ ≤ x ⁻¹ᵁ U) : L :=
  (Scheme.ΓSpecIso (.of L)).hom (x.appLE U ⊤ h r)

theorem fibre_smul {U : X.Opens} (r : Γ(X,U)) (s : Γ(M,U)) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    fibreValue M x (r • s) h = scalarValue x r h • fibreValue M x s h := by
  have e : pullSection M x (r • s) = x.app U r • pullSection M x s :=
    Scheme.Modules.Hom.app_smul _ r s
  unfold fibreValue
  rw [e,Scheme.Modules.map_smul]
  change _ = ((Scheme.ΓSpecIso (.of L)).inv ≫
    (Spec (CommRingCat.of L)).presheaf.map (𝟙 ⊤).op) (scalarValue x r h) • fibreValue M x s h
  simp [scalarValue,Scheme.Hom.appLE]
  rfl

theorem fibre_res {U : X.Opens} (s : Γ(M,⊤)) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    fibreValue M x s le_rfl =
    fibreValue M x (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) h := by
  let a := (Scheme.Modules.pullbackPushforwardAdjunction x).unit.app M
  have nat := a.mapPresheaf.naturality ((homOfLE (le_top : U ≤ ⊤)).op)
  have e := ConcreteCategory.congr_hom nat s
  change pullSection M x (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
    ((Scheme.Modules.pullback x).obj M).presheaf.map
      ((TopologicalSpace.Opens.map x.base).map (homOfLE (le_top : U ≤ ⊤))).op
        (pullSection M x s) at e
  unfold fibreValue
  rw [e,← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl
end
end Q473Plus.Effect.Payload
