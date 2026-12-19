import Q473Plus.Effect.ChartLift
import Q473Plus.Effect.ChartEval
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {R : Type} [CommRing R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

def rawRegular (U : Set X) (s : ∀ y : X, X.presheaf.stalk y) : Prop :=
  ∀ y ∈ U, ∃ (V : X.Opens) (_ : y ∈ V) (t : Γ(X,V)), ∀ z hz, s z = X.presheaf.germ V z hz t

theorem affineRawValue_eq_germ (r : R) (y : X) (hy : y ∈ j ''ᵁ ⊤) :
    affineRawValue j r y = X.presheaf.germ (j ''ᵁ ⊤) y hy (chartLift j r) := by
  obtain ⟨a,ha,rfl⟩ := hy
  apply (ConcreteCategory.bijective_of_isIso (j.stalkMap a)).1
  refine (affineRawValue_map j r a).trans ?_
  refine Eq.trans ?_ (j.germ_stalkMap_apply (j ''ᵁ ⊤) a ⟨a,ha,rfl⟩ (chartLift j r)).symm
  have eq : (j.appIso ⊤).hom (chartLift j r) = (Scheme.ΓSpecIso (.of R)).inv r :=
    ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id _
  rw [j.appIso_hom] at eq
  rw [← eq]
  exact (Spec (.of R)).presheaf.germ_res_apply _ a ha _

theorem affineRawValue_regular (w : R) : rawRegular (j ''ᵁ ⊤) (affineRawValue j w) :=
  fun _ h => ⟨_,h,chartLift j w,affineRawValue_eq_germ j w⟩

theorem rawRegular_section (U : X.Opens) (s : ∀ y : X, X.presheaf.stalk y)
    (hs : rawRegular U s) : ∃ t : Γ(X,U), ∀ y hy, X.presheaf.germ U y hy t = s y := by
  choose V m t ht using fun y : U => hs y y.2
  let W := fun y : U => V y ⊓ U
  let b := fun y : U => X.presheaf.map (homOfLE (inf_le_left : W y ≤ V y)).op (t y)
  have hb (i : U) (z : X) (hz : z ∈ W i) : X.presheaf.germ (W i) z hz (b i) = s z :=
    (X.presheaf.germ_res_apply _ z hz (t i)).trans (ht i z hz.1).symm
  have cov : U ≤ iSup W := fun z hz => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z,hz⟩,m _,hz⟩
  have compat : TopCat.Presheaf.IsCompatible X.presheaf W b := by
    intro i k
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    exact (X.presheaf.germ_res_apply _ z hz (b i)).trans
      ((hb i z hz.1).trans ((hb k z hz.2).symm.trans (X.presheaf.germ_res_apply _ z hz (b k)).symm))
  obtain ⟨u,hu,_⟩ := X.sheaf.existsUnique_gluing' W U (fun _ => homOfLE inf_le_right) cov b compat
  refine ⟨u,fun y hy => ?_⟩
  let i : U := ⟨y,hy⟩
  have hw : y ∈ W i := ⟨m i,hy⟩
  exact (X.presheaf.germ_res_apply (homOfLE inf_le_right) y hw u).symm.trans
    ((congrArg (fun v => X.presheaf.germ (W i) y hw v) (hu i)).trans (hb i y hw))

theorem rawRegular_exists (s : ∀ y : X, X.presheaf.stalk y)
    (hs : rawRegular (j ''ᵁ ⊤) s) : ∃ w : R, ∀ y ∈ j ''ᵁ ⊤, affineRawValue j w y = s y := by
  obtain ⟨u,hu⟩ := rawRegular_section _ s hs
  obtain ⟨w,hw⟩ := (ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (j.appIso ⊤).inv)).2 u
  change chartLift j w = u at hw
  subst u
  exact ⟨w,fun y hy => (affineRawValue_eq_germ j w y hy).trans (hu y hy)⟩
end Q473Plus.Effect.Payload
