import Q473HilbertSampleFibreExtension
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_sample_open_extension473 {K J : Type} [Field K] [NumberField K]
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
              ∀ (M : Type) [Field M] [Algebra K M]
                (extension : markedPoints (Spec.map (CommRingCat.ofHom (algebraMap K L))) M),
                ∃ (b : hilbertChartPoints Ucover p L) (c : hilbertChartPoints Ucover p M),
                  b.2.val ≫ Ucover.f b.1 = y.val ≫ e.inv ∧
                  c.2.val ≫ Ucover.f c.1 = (extension.val ≫ y.val) ≫ e.inv ∧
                  H.classify _ (H.fibre (families b.1) b.2) = y ∧
                  H.fibre (H.fibre (families b.1) b.2) extension = H.fibre (families c.1) c.2 ∧
                  ∃ v : markedPoints (Ucover.f b.1 ≫ p) M,
                    v.val = extension.val ≫ b.2.val ∧
                    v.val ≫ Ucover.f b.1 = c.2.val ≫ Ucover.f c.1 ∧
                    H.fibre (families b.1) v = H.fibre (families c.1) c.2 ∧
                    (H.classify _ (H.fibre (families b.1) v)).val = extension.val ≫ y.val := by
  obtain ⟨i,le,early,ys,dec,pass,w,mem,run,sem,e,hp,hq,extend⟩ :=
    hilbert_sample_fibre_extension473 α field rep table a E U xs valid orbit code x hx
      closed opened classifies Ucover p q refs H u families ambient charts dimY hn dn models
      cover irr pure drop rankDim mark sectionMark
  refine ⟨i,le,early,ys,dec,pass,w,mem,run,sem,e,hp,hq,?_⟩
  intro L _ _ y M _ _ extension
  obtain ⟨b,c,hb,hc,hy,hbc,_⟩ := extend L y M extension
  have base : (extension.val ≫ b.2.val) ≫ (Ucover.f b.1 ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap K M)) := by
    rw [Category.assoc, b.2.property]
    exact extension.property
  let v : markedPoints (Ucover.f b.1 ≫ p) M := ⟨extension.val ≫ b.2.val,base⟩
  have image : (H.classify _ (H.fibre (families b.1) v)).val = extension.val ≫ y.val := by
    rw [H.naturality]
    change (extension.val ≫ b.2.val) ≫ _ = _
    rw [Category.assoc, ← H.naturality (families b.1) b.2, hy]
  refine ⟨b,c,hb,hc,hy,hbc,v,rfl,?_,?_,image⟩
  · change (extension.val ≫ b.2.val) ≫ Ucover.f b.1 = _
    rw [Category.assoc, hb, hc, Category.assoc]
  · rw [← hbc]
    apply (H.classify _).injective
    apply Subtype.ext
    rw [image, H.naturality, hy]
end Q473Plus.Effect.Payload
