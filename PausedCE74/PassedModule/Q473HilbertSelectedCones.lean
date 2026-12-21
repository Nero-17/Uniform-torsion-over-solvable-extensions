import Q473HilbertSelectedFieldLift
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_selected_cones473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] (refs : SchemeCitations) [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (models : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K B.functionField = m)
    (chartAffine : ∀ i, IsAffine (U.X i))
    (basic : ∀ i, ∃ R : CommRingCat.{0}, IsDomain R ∧ ∃ r : R,
      Nonempty (U.X i ≅ (show (Spec R).Opens from PrimeSpectrum.basicOpen r).toScheme))
    (pure : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ i j : U.I₀, genericPoint Y ∈ g '' closure (Set.range (U.f i)) →
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' Set.range (U.f j)) →
      topologicalKrullDim (closure (Set.range (U.f i))) =
        topologicalKrullDim (closure (Set.range (U.f j))))
    (affine : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ j : U.I₀,
      ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : IsDomain A) (_ : IsDomain B)
        (_ : Algebra K A) (_ : Algebra K B) (_ : Algebra.FiniteType K A)
        (_ : Algebra.FiniteType K B) (f : A →ₐ[K] B)
        (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y),
        Function.Injective source ∧ IsOpenMap target ∧ (∀ t, source t ∈ Set.range (U.f j)) ∧
        (∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) ∧
        topologicalKrullDim (closure (Set.range (U.f j))) = ↑(sSup (hilbert473Lengths B)) ∧
        sSup (hilbert473Lengths A) = d) :
    ∃ s : Finset U.I₀, (∀ x : X, ∃ i ∈ s, x ∈ Set.range (U.f i)) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
        (C : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D),
        (Function.Surjective fun a : (Σ i : ↥s, Spec (.of L) ⟶ U.X i.val) =>
          a.2 ≫ H.maps U p families a.1.val) ∧
        ∀ y : markedPoints q L, ∃ i : ↥s, ∃ a : Spec (.of L) ⟶ U.X i.val,
          a ≫ H.maps U p families i.val = y.val ∧
          ∀ z : markedPoints q L,
            (∃ e : (Fin ambient → L) ≃ₗ[L] (Fin ambient → L),
              hilbertPush (fun v => e v) (C.cones y) = C.cones z) ↔
              a ≫ H.maps U p families i.val = z.val := by
  obtain ⟨s, source, base⟩ := hilbert_joint_basic_field_lift473 U p q refs H u families
    α field rep valid orbit D ok ambient embedded d hn dn models chartAffine basic pure affine
  refine ⟨s, source, ?_⟩
  intro L inst alg ext C
  have onto : Function.Surjective fun a : (Σ i : ↥s, Spec (.of L) ⟶ U.X i.val) =>
      a.2 ≫ H.maps U p families a.1.val := by
    intro y
    obtain ⟨i, hi, a, ha, _⟩ := (base Y (𝟙 Y)).2 L y
    exact ⟨⟨⟨i, hi⟩, a⟩, ha.trans (Category.comp_id y)⟩
  refine ⟨onto, ?_⟩
  intro y
  obtain ⟨⟨i, a⟩, ha⟩ := onto y.val
  change a ≫ H.maps U p families i.val = y.val at ha
  refine ⟨i, a, ha, ?_⟩
  intro z
  rw [ha]
  constructor
  · rintro ⟨e, he⟩
    exact congrArg Subtype.val (C.classify y z e he)
  · intro h
    have eq : y = z := Subtype.ext h
    subst z
    refine ⟨LinearEquiv.refl L _, ?_⟩
    funext j
    change (fun w => fun k => w k) '' C.cones y j = C.cones y j
    exact Set.image_id _

end Q473Plus.Effect.Payload
