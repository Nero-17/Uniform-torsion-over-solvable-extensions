import Q473Plus.Effect.ChooseFactors
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S : Type} [Field K] [Field S] [Algebra K S]
  (A : Subalgebra K S) (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]

theorem lift_surj (s : Γ(X,j ''ᵁ ⊤)) : ∃ a : A, chartLift j a = s := by
  let f := j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of A)
  exact ⟨f.hom s,ConcreteCategory.congr_hom f.hom_inv_id s⟩

theorem basic_germ (p : X) (e : X.presheaf.stalk p ≃+* S) (hp : p ∈ j ''ᵁ ⊤)
    (realize : ∀ a : A, e (X.presheaf.germ _ p hp (chartLift j a)) = (a : S))
    (b : A) (hb : (b : S) ≠ 0) (V : X.Opens) (hv : p ∈ V)
    (eq : V = X.basicOpen (chartLift j b)) (w : Γ(X,V)) :
    e (X.presheaf.germ V p hv w) ∈ Algebra.adjoin K (insert (b : S)⁻¹ (A : Set S)) := by
  let i : V ⟶ j ''ᵁ ⊤ := homOfLE (eq ▸ X.basicOpen_le (chartLift j b))
  letI := (X.presheaf.map i.op).hom.toAlgebra
  have ha : IsAffineOpen (j ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion j
  haveI := ha.isLocalization_of_eq_basicOpen (chartLift j b) i eq
  obtain ⟨⟨r,⟨_,n,rfl⟩⟩,hr⟩ := IsLocalization.surj (Submonoid.powers (chartLift j b)) w
  obtain ⟨a,rfl⟩ := lift_surj A j r
  let v := e.toRingHom.comp (X.presheaf.germ V p hv).hom
  have aux (z : A) : v (algebraMap Γ(X,j ''ᵁ ⊤) Γ(X,V) (chartLift j z)) = (z : S) := by
    exact (congrArg e (ConcreteCategory.congr_hom (X.presheaf.germ_res i p hv)
      (chartLift j z))).trans (realize z)
  have q := congrArg v hr
  change v (w * algebraMap _ _ (chartLift j b ^ n)) = v (algebraMap _ _ (chartLift j a)) at q
  rw [map_mul,map_pow,map_pow,aux,aux] at q
  change v w ∈ _
  rw [← mul_inv_cancel_right₀ (pow_ne_zero n hb) (v w),q,← inv_pow]
  exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ a.property))
    (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
end
end Q473Plus.Effect.Payload
