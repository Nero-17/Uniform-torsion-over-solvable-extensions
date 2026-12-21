import Q473HilbertSampleChartReadback
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_sample_marked_readback473 {K J : Type} [Field K] [NumberField K]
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
          ∃ (g : X ⟶ Y) (back : Y ⟶ X),
            g ≫ back = 𝟙 X ∧ back ≫ g = 𝟙 Y ∧ g ≫ q = p ∧ back ≫ p = q ∧
            (∀ i, Ucover.f i ≫ g = H.maps Ucover p families i) ∧
            (∀ i, H.maps Ucover p families i ≫ back = Ucover.f i) ∧
            ∃! M : Option (Fin (rankDim + rankDim)) → (X ⟶ Z),
              (∀ k, M k ≫ u = g) ∧
              (∀ k, back ≫ M k = mark k) ∧
              (∀ i k, Ucover.f i ≫ M k = H.maps Ucover p families i ≫ mark k) ∧
              ∀ (L : Type) [Field L] [Algebra K L] (b : hilbertChartPoints Ucover p L) k,
                (b.2.val ≫ Ucover.f b.1) ≫ M k =
                  (H.classify _ (H.fibre (families b.1) b.2)).val ≫ mark k := by
  obtain ⟨i,le,early,ys,dec,pass,y,mem,run,sem,g,back,left,right,hp,hq,hg,hb,read⟩ :=
    hilbert_sample_chart_readback473 α field rep table a E U xs valid orbit code x hx
      closed opened classifies Ucover p q refs H u families ambient charts dimY hn dn models
      cover irr pure drop
  refine ⟨i,le,early,ys,dec,pass,y,mem,run,sem,g,back,left,right,hp,hq,hg,hb,
    (fun k => g ≫ mark k), ⟨?_,?_,?_,?_⟩,?_⟩
  · intro k
    rw [Category.assoc, sectionMark, Category.comp_id]
  · intro k
    rw [← Category.assoc, right, Category.id_comp]
  · intro t k
    rw [← Category.assoc, hg]
  · intro L _ _ b k
    rw [← Category.assoc, (read L b).2]
  · intro N hN
    funext k
    change N k = g ≫ mark k
    rw [← hN.2.1 k, ← Category.assoc, left, Category.id_comp]
end Q473Plus.Effect.Payload
