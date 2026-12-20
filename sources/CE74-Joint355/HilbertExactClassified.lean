import HilbertSmoothClassified
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option maxHeartbeats 4600000

theorem hilbertTreeCover {K I : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ)
    (b : I → ℕ → ℕ)
    (hb : ∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) (b i e)) :
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (eqs i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ degreeMaximum D (fun e => ∑ i, b i e) := by
  classical
  intro L _ _ _ hd Y chart cover
  have hp : 1 ≤ Module.finrank K L := Module.finrank_pos
  have each (i : I) : Nonempty (points (eqs i) L ↪ Fin (b i (Module.finrank K L))) := by
    obtain ⟨f,hm,hs,he,⟨u⟩⟩ := field_fibre (L := L) (eqs i)
    obtain ⟨v⟩ := coefficient_embedding (eqs i) f hm hs he
    obtain ⟨w⟩ := coefficient_family_bound (eqs i) (fun i : Fin (Module.finrank K L) => f.coeff i.val)
      (cut_bound (eqs i) _ (hb i _ hp hd).sound)
    exact ⟨(u.trans v).trans w⟩
  let w : (Σ i, points (eqs i) L) ↪ Σ i, Fin (b i (Module.finrank K L)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl I) (fun i => (each i).some)
  have := Finite.of_injective w w.injective
  have := Finite.of_surjective chart cover
  refine ⟨inferInstance, (Nat.card_le_card_of_surjective chart cover).trans
    ((Nat.card_le_card_of_injective w w.injective).trans ?_)⟩
  have h : (∑ i, b i (Module.finrank K L)) ≤ degreeMaximum D (fun e => ∑ i, b i e) :=
    Finset.le_sup (f := fun e => ∑ i, b i e) (Finset.mem_Icc.mpr ⟨hp,hd⟩)
  simpa [Nat.card_eq_fintype_card, Fintype.card_sigma] using h
#print axioms hilbertTreeCover
end Q473Plus.Effect.Degree


namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_exact_classified_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (hilbertChartEquations U p i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      ChildTags.DominantChartInput d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        ∀ (W : Type) (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          Finite W ∧ Nat.card W ≤ degreeMaximum degree (fun e => ∑ i, b i e) := by
  obtain ⟨b,trees,g,hg,hbase,iso,_⟩ := hilbert_smooth_classified_count U p q refs H u families
    α field rep valid orbit D ok ambient chartsData degree solvers ext geometry gt ref complexRef empty charts
  let E := hilbertChartEquations U p
  obtain ⟨eqv,base⟩ := (hilbert_cover_presentation U p).choose_spec.choose_spec
  have count := hilbertTreeCover (fun i => hilbertEquations (E i)) degree b trees
  refine ⟨b,trees,g,hg,hbase,iso,?_⟩
  intro L _ _ _ hL W w
  obtain ⟨chart,surj⟩ := hilbert_affine_cover U p E eqv base L
  obtain ⟨hf,hc⟩ := hilbert_points_bound g hbase (count L hL chart surj)
  let j : W ↪ markedPoints q L :=
    w.trans (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).toEmbedding
  letI := hf
  exact ⟨Finite.of_injective j j.injective, (Nat.card_le_card_of_injective j j.injective).trans hc⟩

#print axioms hilbert_exact_classified_count
end Q473Plus.Effect.Payload

