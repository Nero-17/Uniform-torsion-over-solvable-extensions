import Q473HilbertCountInt
import ClassBijective
import HilbertGlue
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_count_geometric_lifts {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ H.maps U p families i =
      pullback.snd (U.f i) (U.f j) ≫ H.maps U p families j)
    (lift : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Spec (.of F) ⟶ Y),
      ∃ i, ∃ a : Spec (.of F) ⟶ U.X i, a ≫ H.maps U p families i = y)
    (uniq : ∀ i j (x : U.X i) (y : U.X j),
      H.maps U p families i x = H.maps U p families j y → U.f i x = U.f j y)
    (dom : ∀ C : irreducibleComponents X, ∃ i, ∃ x : U.X i,
      IsGenericPoint (U.f i x) C.val ∧ H.maps U p families i x = genericPoint Y)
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
    Nonempty X ∧ ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        ∀ (W : Type) (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          Finite W ∧ Nat.card W ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨g, ⟨hg, _⟩, _⟩ := hilbert_glue_over U p q (H.maps U p families)
    compat (H.maps_base U p families)
  have surj : Function.Surjective g := by
    intro y
    let F := AlgebraicClosure (Y.residueField y)
    let v := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) F))
    obtain ⟨i,a,ha⟩ := lift F (v ≫ Y.fromSpecResidueField y)
    let z : Spec (.of F) := Classical.arbitrary _
    refine ⟨(a ≫ U.f i) z, ?_⟩
    change ((a ≫ U.f i) ≫ g) z = y
    rw [Category.assoc, hg, ha]
    change Y.fromSpecResidueField y (v z) = y
    simp
  have cover (x : X) : ∃ i, ∃ z : U.X i, U.f i z = x := by
    have hx : x ∈ (⨆ i, (U.f i).opensRange) := by
      rw [U.iSup_opensRange]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  have inj : Function.Injective g := by
    intro x y h
    obtain ⟨i, a, rfl⟩ := cover x
    obtain ⟨j, b, rfl⟩ := cover y
    apply uniq i j a b
    rw [← hg i, ← hg j]
    exact h
  obtain ⟨x, _⟩ := surj (genericPoint Y)
  refine ⟨⟨x⟩, hilbert_smooth_classified_count_components U p q refs H u families
    g hg ⟨inj, surj⟩ (Or.inl ?_) α field rep valid orbit D ok ambient chartsData degree
    solvers ext geometry gt ref complexRef empty charts⟩
  intro C
  obtain ⟨i,a,ha,he⟩ := dom C
  refine ⟨U.f i a, ha, ?_⟩
  change (U.f i ≫ g) a = genericPoint Y
  rw [hg, he]

#print axioms hilbert_count_geometric_lifts
end Q473Plus.Effect.Payload

