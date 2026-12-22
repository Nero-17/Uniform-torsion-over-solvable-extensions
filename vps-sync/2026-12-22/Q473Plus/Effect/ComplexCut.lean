import Q473Plus.Effect.TensorFrames
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k : Type} [Field k] (F : GeometricFamily k)

/-- Test general type on a nonempty open of each integral smooth projective
model immersed in a geometric fibre. The test is independent of the
chosen compactification and does not ask that the base be of general type. -/
def FibreAt (E : Type) [Field E] : Prop :=
  ∀ (b : Spec (CommRingCat.of E) ⟶ F.B)
    {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of E))
    [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift t g)] (U : X.Opens) [Nonempty U]
    (i : U.toScheme ⟶ F.X) (eq : i ≫ F.π = (U.ι ≫ t) ≫ b)
    [IsImmersion (pullback.lift i (U.ι ≫ t) eq)] (n : ℕ), 0 < n →
    topologicalKrullDim X = n → ∃ D, fixedCanonical t D ∧ ratioDimension t D = n


variable {F} {G : GeometricFamily k}
variable {E : Type} [Field E]
theorem FibreAt.restrict (prop : F.FibreAt E)
    (i : G.X ⟶ F.X) (u : G.B ⟶ F.B) (eq : i ≫ F.π = G.π ≫ u)
    (hi : IsImmersion (pullback.lift i G.π eq)) : G.FibreAt E := by
  intro b X _ t _ _ I _ g _ U _ j w hj n hn dim
  have e : (j ≫ i) ≫ F.π = (U.ι ≫ t) ≫ b ≫ u := by
    rw [Category.assoc,eq,← Category.assoc,w,Category.assoc]
  have hm : IsImmersion (pullback.lift (j ≫ i) (U.ι ≫ t) e) :=
    relative_immersion_comp w eq hj hi
  exact prop (b ≫ u) t g U (j ≫ i) e n hn dim

theorem FibreGeneralType.at_field [IsAlgClosed E] (h : F.FibreGeneralType) : F.FibreAt E := fun b => h b
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes
variable {R J : Type} [Field R] [CharZero R] (A : Set (MvPolynomial J R)) (d : ℕ)
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem cut_general_at (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (refs : SchemeReferences)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of E))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)],
      schnellOnModel t)
    (gt : ∀ {K : Type} [Field K] [Algebra E K]
      (ι : R →+* E) (y : algebraPoints (MvPolynomial.map ι '' A) K),
      GeneralType E (IntermediateField.adjoin E (Set.range y.val))) :
    (cutFamily A d).FibreAt E := by
  intro b X _ t _ _ I _ g _ U _ i eq hi dim hd hdim
  letI := baseField t
  obtain ⟨q,hq,hqt⟩ := generic_open_mono t U
  let f := q ≫ i ≫ cutIncl A d
  have sq : f ≫ (coefficientFamily A d).π =
      Spec.map (CommRingCat.ofHom (algebraMap E X.functionField)) ≫ b ≫ cutBase A d := by
    unfold f
    rw [Category.assoc,Category.assoc,cut_square,← Category.assoc i,eq,
      Category.assoc,← Category.assoc q,hqt]
  obtain ⟨ι,a,z,ho,he,hz⟩ := cut_coordinates A d (b ≫ cutBase A d) f sq
    (cut_mem A d (i (q (IsLocalRing.closedPoint X.functionField))))
    (fun u v => cut_joint A d b i (U.ι ≫ t) eq q hqt u v)
  have proj := projective_fin t g
  have schnell := geometry t g
  have sep : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace t
  let C := X.affineCover.finiteSubcover
  have aff (j : C.I₀) : IsAffineOpen (C.f j).opensRange := by
    have : IsAffine (C.X j) := by
      unfold C
      erw [X.affineCover.finiteSubcover_X j]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  exact coefficient_ratio_on_model t refs proj (fun j => (C.f j).opensRange) aff
    C.iSup_opensRange schnell (tensor_frames t) hd hdim ι a A (gt ι) z ho he hz
#print axioms cut_general_at
end Q473Plus.Effect.Degree
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
variable {R : Type} [Field R] [CharZero R]
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem complex_coefficient_count {I L : Type} [Field L] [Algebra R L] [FiniteDimensional R L]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (citations : SchemeCitations)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (ι : R →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (bound : Ranked R → ℕ)
    (count : ∀ i d, 1 ≤ d → d ≤ D → (cutRanked (A i) d).family.FibreAt ℂ →
      familyBound (cutRanked (A i) d).family (bound (cutRanked (A i) d)))
    (hd : Module.finrank R L ≤ D) {Y : Type}
    (chart : (Σ i, points (A i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (fun d => bound (cutRanked (A i) d)) := by
  apply cut_degree_charts A D (fun i d => bound (cutRanked (A i) d)) _ hd chart cover
  intro i d pos le
  apply count i d pos le
  exact cut_general_at (A i) d ℂ (scheme_references citations) geometry (gt i)
#print axioms complex_coefficient_count
end Q473Plus.Effect.Degree
