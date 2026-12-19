import Q473Plus.Effect.FullLift
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] (π : X ⟶ Spec (CommRingCat.of K))
omit [IsIntegral X] in
theorem chart_base_value (y : Spec (CommRingCat.of K) ⟶ X) (hy : y ≫ π = 𝟙 _)
    {V : X.Opens} (h : ⊤ ≤ y ⁻¹ᵁ V) (a : K) :
    chartScalar y h (baseRing π V a) = a := by
  have eq : X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ y.appLE V ⊤ h = y.appTop := by
    erw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]
  have e : (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ y.appLE V ⊤ h ≫
      (Scheme.ΓSpecIso (.of K)).hom = 𝟙 _ := by
    rw [← Category.assoc _ (y.appLE V ⊤ h),eq,← Category.assoc π.appTop,
      ← Scheme.Hom.comp_appTop,hy]
    simp
  exact ConcreteCategory.congr_hom e a

set_option maxHeartbeats 1200000 in
theorem proper_cut (g : X ⟶ projective I) {n m : ℕ} (e : Fin n ≃ I)
    (C : (Fin m → Fin n) → K) (i : live g)
    (nz : letI := baseField π
          ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0)
    (zero : ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, C w * ∏ a, v (w a) = 0) :
    ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  let := baseField π
  let V := projectiveOpen g i
  let : Nonempty V := ⟨⟨_,live_point g i⟩⟩
  let s : Γ(X,V) := ∑ w, baseRing π V (C w) * ∏ a, allRatio g (e (w a)) i
  refine ⟨(X.basicOpen s : Set X)ᶜ,(X.basicOpen s).isOpen.isClosed_compl,?_,?_⟩
  · apply not_not.mpr
    apply (X.mem_basicOpen s _ (live_point g i)).mpr
    change IsUnit (X.germToFunctionField V s : X.functionField)
    apply isUnit_iff_ne_zero.mpr
    simp only [s,map_sum,map_mul,map_prod,base_germ]
    simp only [Algebra.smul_def] at nz
    exact nz
  intro y hy hit
  have h : ⊤ ≤ y ⁻¹ᵁ V := by
    intro x _
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact X.basicOpen_le s hit
  have z := zero y hy (fun j => chartScalar y h (allRatio g (e j) i)) (by
    simpa [Function.comp_def] using all_coordinates g y i h)
  have hz : chartScalar y h s = 0 := by
    unfold chartScalar s
    simp only [map_sum,map_mul,map_prod]
    have hb := chart_base_value π y hy h
    unfold chartScalar at hb
    simp only [hb]
    exact z
  have he : y ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (chartScalar y h s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  rw [hz,PrimeSpectrum.basicOpen_zero] at he
  exact (show IsLocalRing.closedPoint K ∈ (⊥ : (Spec (CommRingCat.of K)).Opens) from
    he.le hit)
end
end Q473Plus.Effect.Payload
