import Q473Plus.Effect.Rechart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {V : X.Opens} (hv : IsAffineOpen V)
  {R : Type} [CommRing R] (b : Γ(X,V) ≃+* R)

theorem rechart_base {K : Type} [Field K] [Algebra K R] (π : X ⟶ Spec (CommRingCat.of K))
    (compat : ∀ a : K, b (baseRing π V a) = algebraMap K R a) :
    rechart hv b ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  let j := rechart hv b
  have g : ⊤ ≤ j ⁻¹ᵁ V := by
    rw [← rechart_range hv b]
    exact (j.preimage_image_eq ⊤).ge
  have eq : X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ j.appLE V ⊤ g = j.appTop := by
    erw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop,← cancel_mono (Scheme.ΓSpecIso (.of R)).hom,
    ← cancel_epi (Scheme.ΓSpecIso (.of K)).inv]
  rw [Category.assoc,Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  change _ ≫ (π.appTop ≫ j.appTop) ≫ _ = _
  rw [← eq,Category.assoc,Category.assoc,rechart_app hv b g]
  ext a
  exact compat a

theorem rechart_germ (p : X) (hp : p ∈ rechart hv b ''ᵁ ⊤) (hV : p ∈ V) (s : Γ(X,V)) :
    X.presheaf.germ _ p hp (chartLift (rechart hv b) (b s)) =
      X.presheaf.germ _ p hV s := by
  let j := rechart hv b
  let i := homOfLE (rechart_range hv b).le
  have q : chartLift j (b s) = X.presheaf.map i.op s := by
    apply (j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (.of R)).hom ((j.appIso ⊤).hom _) = (Scheme.ΓSpecIso (.of R)).hom ((j.appIso ⊤).hom _)
    rw [j.appIso_hom']
    change chartScalar j (j.preimage_image_eq ⊤).ge (chartLift j (b s)) = chartScalar j (j.preimage_image_eq ⊤).ge (X.presheaf.map i.op s)
    rw [chartLift_value]
    unfold chartScalar
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Category.assoc]
    erw [Scheme.Hom.map_appLE]
    exact (ConcreteCategory.congr_hom (rechart_app hv b _) s).symm
  rw [q]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res i p hp) s
end
end Q473Plus.Effect.Payload
