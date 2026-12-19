import Q473Plus.Effect.Rotate
import Q473Plus.Effect.RechartBase
import Q473Plus.Effect.SectionNonempty
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)

private theorem norm_open (y : Spec (CommRingCat.of Ω) ⟶ X) (v : I → Ω)
    (hv : hasCoordinates (y ≫ g) v) (i : I) (hi : v i = 1) :
    ⊤ ≤ y ⁻¹ᵁ (g ⁻¹ᵁ coordOpen i) := by
  have h : y (IsLocalRing.closedPoint Ω) ∈ iSup (projectiveOpen g) := by
    rw [projective_cover]; trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have hj' : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g j := by
    intro z _
    rw [Subsingleton.elim z (IsLocalRing.closedPoint Ω)]
    exact hj
  have e := (coordinates_scalar g y j hj' v hv).2 i
  let s := allRatio g i j
  have hu : IsUnit (chartScalar y hj' s) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    change v i = v j.val * chartScalar y hj' s at e
    rw [hi,hz,mul_zero] at e
    exact one_ne_zero e
  have he : y ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (chartScalar y hj' s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  have ht : ⊤ ≤ y ⁻¹ᵁ X.basicOpen s := by
    rw [he]
    intro z _
    exact fun hz => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
  unfold s allRatio at ht
  rw [← Scheme.preimage_basicOpen,← coord_cut] at ht
  exact fun z hz => (ht hz).2

omit [IsIntegral X] in
private theorem base_scalar (y : Spec (CommRingCat.of Ω) ⟶ X)
    (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    {V : X.Opens} (h : ⊤ ≤ y ⁻¹ᵁ V) (a : K) :
    chartScalar y h (baseRing π V a) = algebraMap K Ω a := by
  have eq : X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ y.appLE V ⊤ h = y.appTop := by
    erw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]
  have e : (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ y.appLE V ⊤ h ≫
      (Scheme.ΓSpecIso (.of Ω)).hom = CommRingCat.ofHom (algebraMap K Ω) := by
    rw [← Category.assoc _ (y.appLE V ⊤ h),eq,← Category.assoc π.appTop,
      ← Scheme.Hom.comp_appTop,hy,Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom e a

set_option maxHeartbeats 1000000 in
theorem standard_patch_points [IsClosedImmersion (prod.lift π g)] {n : ℕ}
    (e : Fin n ≃ I) (i : Fin n) (u : Fin n → Ω) :
    letI := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
    (∃ f : Γ(X,g ⁻¹ᵁ coordOpen (e i)) →ₐ[K] Ω,
      ∀ j, f (g.app _ (coordRatio (e j) (e i))) = u j) ↔
    (u i = 1 ∧ ∃ y : Spec (CommRingCat.of Ω) ⟶ X,
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧ hasCoordinates (y ≫ g) (u ∘ e.symm)) := by
  let V := g ⁻¹ᵁ coordOpen (e i)
  let _ := (baseRing π V).toAlgebra
  constructor
  · rintro ⟨f,hf⟩
    let k : live g := ⟨e i,(section_nonempty V).mp f.toRingHom.domain_nontrivial⟩
    have av : IsAffineOpen V := projective_affine g π k
    let j := rechart av (RingEquiv.refl _)
    have hj : ⊤ ≤ j ⁻¹ᵁ V := by
      have a := (j.preimage_image_eq ⊤).ge
      exact a.trans ((TopologicalSpace.Opens.map j.base).map
        (homOfLE (show j ''ᵁ ⊤ ≤ V from (rechart_range av (RingEquiv.refl _)).le))).le
    have hb : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,V))) :=
      rechart_base av (RingEquiv.refl _) π (fun _ => rfl)
    refine ⟨?_,chartPoint j f,?_,?_⟩
    · exact (hf i).symm.trans ((congrArg f (all_ratio_self g k)).trans (map_one f))
    · rw [chartPoint,Category.assoc,hb,← Spec.map_comp]
      congr 1
      ext a
      exact f.commutes a
    · have he : u ∘ e.symm = fun l => chartScalar (chartPoint j f) (in_chart j f hj) (allRatio g l k) := by
        funext l
        obtain ⟨a,rfl⟩ := e.surjective l
        rw [Function.comp_apply,Equiv.symm_apply_apply,← hf]
        have ht := affine_value j f hj (allRatio g (e a) k)
        have hr : chartScalar j hj (allRatio g (e a) k) = allRatio g (e a) k :=
          ConcreteCategory.congr_hom (rechart_app av (RingEquiv.refl _) hj) _
        rw [hr] at ht
        exact ht.symm
      rw [he]
      exact all_coordinates g _ k _
  · rintro ⟨hu,y,hy,hv⟩
    have h := norm_open g y _ hv (e i) (by simp [hu])
    let k : live g := ⟨e i,⟨⟨y (IsLocalRing.closedPoint Ω),h (show IsLocalRing.closedPoint Ω ∈
      (⊤ : (Spec (CommRingCat.of Ω)).Opens) from trivial)⟩⟩⟩
    refine ⟨⟨(y.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom,base_scalar π y hy h⟩,?_⟩
    intro j
    have eq := (coordinates_scalar g y k h _ hv).2 (e j)
    change u (e.symm (e j)) = u (e.symm (e i)) * _ at eq
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,hu,one_mul] at eq
    exact eq.symm
end
end Q473Plus.Effect.Payload

