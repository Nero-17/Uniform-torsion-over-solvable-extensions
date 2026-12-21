import Q473HilbertSampleLiftIndependent
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_sample_fibre_unique473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (x : J × Fin d → K) (hx : x ∈ xs)
    (closed : ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (opened : ∀ s ∈ U, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
      (Empty.elim : Empty → ℂ))
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (Ucover : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (Ucover.f i ≫ p))
    (ambient : ℕ)
    (charts : ∀ x, runFieldChart α table d a E U [x] = true →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit (code x)))
    [Algebra K Y.functionField] (dimY : ℕ)
    (hn : Algebra.trdeg K Y.functionField = dimY)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = dimY)
    (models : ∀ (g : X ⟶ Y), (∀ i, Ucover.f i ≫ g = H.maps Ucover p families i) → g ≫ q = p → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K B.functionField = m)
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (Ucover.f i))
    (irr : ∀ i : Ucover.I₀, IrreducibleSpace (Ucover.X i))
    (pure : ∀ i j, topologicalKrullDim (closure (Set.range (Ucover.f i))) =
      topologicalKrullDim (closure (Set.range (Ucover.f j))))
    (drop : ∀ (g : X ⟶ Y), (∀ i, Ucover.f i ≫ g = H.maps Ucover p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y)))
    (rankDim : ℕ)
    (mark : Option (Fin (rankDim + rankDim)) → (Y ⟶ Z))
    (sectionMark : ∀ k, mark k ≫ u = 𝟙 Y) :
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          ∃ e : X ≅ Y, e.hom ≫ q = p ∧ e.inv ≫ p = q ∧
            ∀ (L : Type) [Field L] [Algebra K L] (y : markedPoints q L),
              (∃! F : H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))),
                H.classify _ F = y ∧
                ∃ b : hilbertChartPoints Ucover p L,
                  b.2.val ≫ Ucover.f b.1 = y.val ≫ e.inv ∧ F = H.fibre (families b.1) b.2) ∧
              ∃! x : markedPoints p L, x.val ≫ e.hom = y.val := by
  obtain ⟨i,le,early,ys,dec,pass,w,mem,run,sem,e,hp,hq,lift⟩ :=
    hilbert_sample_lift_independent473 α field rep table a E U xs valid orbit code x hx
      closed opened classifies Ucover p q refs H u families ambient charts dimY hn dn models
      cover irr pure drop rankDim mark sectionMark
  refine ⟨i,le,early,ys,dec,pass,w,mem,run,sem,e,hp,hq,?_⟩
  intro L _ _ y
  obtain ⟨b, hb, hc⟩ := (lift L y).1
  have eq : H.classify _ (H.fibre (families b.1) b.2) = y := Subtype.ext hc
  constructor
  · refine ⟨H.fibre (families b.1) b.2, ⟨eq, b, hb, rfl⟩, ?_⟩
    intro F hF
    exact (H.classify _).injective (hF.1.trans eq.symm)
  · have base : (y.val ≫ e.inv) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [Category.assoc, hq]
      exact y.property
    refine ⟨⟨y.val ≫ e.inv, base⟩, ?_, ?_⟩
    · change (y.val ≫ e.inv) ≫ e.hom = y.val
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro z hz
      apply Subtype.ext
      change z.val = y.val ≫ e.inv
      rw [← hz, Category.assoc, e.hom_inv_id, Category.comp_id]
end Q473Plus.Effect.Payload
