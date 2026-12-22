import Q473Plus.Effect.FixedCanonical
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
open PresheafOfModulesOfCommRing DifferentialsConstruction
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def constantBase : (Functor.const X.Opensᵒᵖ).obj (CommRingCat.of K) ⟶ X.presheaf where
  app U := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op
  naturality := by
    intro U V f
    simp only [Functor.const_obj_map,Category.assoc,← Functor.map_comp]
    rfl

abbrev rawForms := relativeDifferentials' (constantBase π)
def relativeForms : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (rawForms π)

variable {M : PresheafOfModulesOfCommRing.{0} X.presheaf}

def toConstant (d : M.Derivation (F := TopologicalSpace.Opens.map π.base) π.c) :
    M.Derivation' (constantBase π) where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := by
    intro U a
    change d.d (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op
      (π.appTop ((Scheme.ΓSpecIso (.of K)).inv a))) = 0
    rw [d.d_map]
    erw [d.d_app (X := op ⊤),map_zero]

def fromConstant (d : M.Derivation' (constantBase π)) :
    M.Derivation (F := TopologicalSpace.Opens.map π.base) π.c where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := by
    rintro ⟨V⟩ a
    by_cases h : Nonempty V
    · have eq : V = ⊤ := by
        obtain ⟨⟨x,hx⟩⟩ := h
        apply top_unique
        intro y _
        rwa [Subsingleton.elim y x]
      subst V
      obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of K)).inv).2 a
      have he := d.d_app (X := op ⊤) b
      change d.d (X.presheaf.map (𝟙 (op ⊤)) (π.appTop ((Scheme.ΓSpecIso (.of K)).inv b))) = 0 at he
      rw [X.presheaf.map_id] at he
      exact he
    · have eq : V = ⊥ := by
        apply bot_unique
        intro y hy
        exact (h ⟨⟨y,hy⟩⟩).elim
      subst V
      rw [Subsingleton.elim a 0,map_zero,map_zero]

def relativeD : PresheafOfModulesOfCommRing.Derivation
    (F := TopologicalSpace.Opens.map π.base) (relativeForms π).val π.c :=
  (fromConstant π (derivation' (constantBase π))).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (rawForms π))

theorem relativeD_bijective (N : X.Modules) :
    Function.Bijective (fun h : relativeForms π ⟶ N => (relativeD π).postcomp h.val) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let E := adj.homEquiv (rawForms π) N
  let u := isUniversal' (constantBase π)
  constructor
  · intro f g he
    apply E.injective
    apply u.postcomp_injective
    exact congrArg (toConstant π) he
  · intro d
    let h := u.desc (toConstant π d)
    refine ⟨E.symm h, ?_⟩
    have eq : (derivation' (constantBase π)).postcomp h = toConstant π d := u.fac (toConstant π d)
    rw [← E.apply_symm_apply h] at eq
    exact congrArg (fromConstant π) eq

end
end Q473Plus.Effect.Payload
