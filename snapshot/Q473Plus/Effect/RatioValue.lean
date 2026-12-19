import Q473Plus.Effect.AllRatio
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {I R T : Type} [CommRing R] [CommRing T] {X : Scheme.{0}} [IsIntegral X]
  (g : X ⟶ projective I) (x : Spec (CommRingCat.of R) ⟶ X)

theorem scalar_res {U V : X.Opens} (i : U ⟶ V) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(X,V)) :
    chartScalar x h (X.presheaf.map i.op s) = chartScalar x h' s := by
  unfold chartScalar
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Category.assoc]
  erw [Scheme.Hom.map_appLE]
  rfl

theorem scalar_change {V : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(X,V)) (f : R →+* T)
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ x) ⁻¹ᵁ V) :
    f (chartScalar x h s) = chartScalar (Spec.map (CommRingCat.ofHom f) ≫ x) h' s := by
  let m := Spec.map (CommRingCat.ofHom f)
  have e := Scheme.Hom.appLE_comp_appLE m x V ⊤ ⊤ h le_rfl
  rw [show m.appLE ⊤ ⊤ le_rfl = m.appTop from m.appLE_eq_app] at e
  have eq := congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of T)).hom) e
  unfold m at eq
  rw [Category.assoc,Scheme.ΓSpecIso_naturality] at eq
  exact ConcreteCategory.congr_hom eq s

theorem scalar_ratio (i : I) (j k : live g) (hj : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g j)
    (hk : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g k) :
    chartScalar x hk (allRatio g j.val k) * chartScalar (U := coordOpen j.val) (x ≫ g) hj (coordRatio i j.val) =
      chartScalar x hk (allRatio g i k) := by
  let V := projectiveOpen g j ⊓ projectiveOpen g k
  have hv : ⊤ ≤ x ⁻¹ᵁ V := fun z hz => ⟨hj hz,hk hz⟩
  let v := x.appLE V ⊤ hv ≫ (Scheme.ΓSpecIso (.of R)).hom
  have h := congrArg v (all_ratio_mul g i j k)
  rw [map_mul] at h
  change chartScalar x hv _ * chartScalar x hv _ = chartScalar x hv _ at h
  rw [scalar_res x _ hv hj,scalar_res x _ hv hk,scalar_res x _ hv hk,mul_comm] at h
  have e := Scheme.Hom.appLE_comp_appLE x g (coordOpen j.val) (projectiveOpen g j) ⊤ le_rfl hj
  rw [Scheme.Hom.appLE_eq_app] at e
  unfold chartScalar
  rw [← e,ConcreteCategory.comp_apply]
  exact h
end
end Q473Plus.Effect.Payload
