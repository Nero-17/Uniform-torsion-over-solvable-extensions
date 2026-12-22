import Q473Plus.Effect.AllCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {Ω I : Type} [Field Ω] (y : Spec (CommRingCat.of Ω) ⟶ projective I)
    (x : I → Ω) (hx : hasCoordinates y x)
include hx
set_option maxHeartbeats 700000

theorem coordinate_mul_scalar (i j : I) (h : ⊤ ≤ y ⁻¹ᵁ coordOpen i) :
    x i * chartScalar y h (coordRatio j i) = x j := by
  have e := hx.2 (RingHom.id Ω) i j
  have he : Spec.map (CommRingCat.ofHom (RingHom.id Ω)) ≫ y = y := by
    change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ y = y
    rw [Spec.map_id,Category.id_comp]
  rw [he] at e
  exact e h

theorem coordinate_open_iff (i : I) : (⊤ ≤ y ⁻¹ᵁ coordOpen i) ↔ x i ≠ 0 := by
  constructor
  · intro h hz
    have bad : Ideal.span (Set.range x) ≤ (⊥ : Ideal Ω) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [← coordinate_mul_scalar y x hx i j h,hz,zero_mul]
      exact Submodule.zero_mem _
    rw [hx.1] at bad
    exact top_ne_bot (le_antisymm bad bot_le)
  intro hn
  have h : y (IsLocalRing.closedPoint Ω) ∈ iSup (coordOpen (I := I)) := by
    rw [coord_cover]; trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have hj' : ⊤ ≤ y ⁻¹ᵁ coordOpen j := by
    intro z _
    rw [Subsingleton.elim z (IsLocalRing.closedPoint Ω)]
    exact hj
  let s := coordRatio i j
  have hu : IsUnit (chartScalar y hj' s) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hn
    rw [← coordinate_mul_scalar y x hx j i hj',hz,mul_zero]
  have he : y ⁻¹ᵁ (projective I).basicOpen s = PrimeSpectrum.basicOpen (chartScalar y hj' s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  have ht : ⊤ ≤ y ⁻¹ᵁ (projective I).basicOpen s := by
    rw [he]
    intro z _
    exact fun hz => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
  unfold s at ht
  rw [← coord_cut] at ht
  exact fun z hz => (ht hz).2

theorem coordinate_scalar (i j : I) (h : ⊤ ≤ y ⁻¹ᵁ coordOpen i) :
    chartScalar y h (coordRatio j i) = x j / x i := by
  apply (eq_div_iff ((coordinate_open_iff y x hx i).mp h)).mpr
  rw [mul_comm,coordinate_mul_scalar y x hx i j h]

end Q473Plus.Effect.Payload
