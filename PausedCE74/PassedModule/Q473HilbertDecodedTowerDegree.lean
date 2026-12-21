import Q473HilbertDecodedDegree
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof.Extend19
theorem hilbert_decoded_tower_degree473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n r : ℕ} [Encodable (J × Fin r → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin r → K)
    (E nonzero : List (EquationCode J)) (xs : List (J × Fin r → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin r → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a E nonzero xs valid orbit code
      (fieldDecision decideAtlas α field rep) = true)
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [Smooth q] (refs : SchemeCitations) [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (ambient : ℕ)
    (cones : ∀ x, runFieldChart α table r a E nonzero [x] = true →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (code x)))
    (V : X → Set X) (ho : ∀ x, IsOpen (V x))
    (hi : ∀ x, IsIrreducible (V x)) (hx : ∀ x, x ∈ V x)
    (A B : X → Type) [∀ x, CommRing (A x)] [∀ x, IsDomain (A x)]
    [∀ x, CommRing (B x)] [∀ x, IsDomain (B x)]
    [∀ x, Algebra K (A x)] [∀ x, Algebra K (B x)]
    [∀ x, Algebra.FiniteType K (A x)] [∀ x, Algebra.FiniteType K (B x)]
    (f : ∀ x, A x →ₐ[K] B x)
    (idx : X → U.I₀) (lift : ∀ x, PrimeSpectrum (B x) → U.X (idx x))
    (target : ∀ x, PrimeSpectrum (A x) → Y)
    (sinj : ∀ x, Function.Injective (fun t => U.f (idx x) (lift x t)))
    (op : ∀ x, IsOpenMap (target x))
    (inside : ∀ x t, U.f (idx x) (lift x t) ∈ V x)
    (square : ∀ x t, H.maps U p families (idx x) (lift x t) =
      target x (PrimeSpectrum.comap (f x).toRingHom t))
    (pureDim : ∀ x y, sSup (hilbert473Lengths (B x)) = sSup (hilbert473Lengths (B y)))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (targetBound : ∀ x, sSup (hilbert473Lengths (A x)) ≤ d)
    (componentBound : ∀ W : irreducibleComponents X,
      topologicalKrullDim W.val ≤
        ((sSup (hilbert473Lengths (B (genericPoints.ofComponent W).val)) : ℕ) : WithBot ℕ∞))
    (models : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (T : Scheme.{0}) (_ : IsIntegral T) (i : T ⟶ X)
        (hi : i (genericPoint T) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint T) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K T.functionField = m)
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (F : Type) [Field F] [NumberField F] (groupOrder : ℕ)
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
    let test := fun ys => chartOrbitHit α table a E nonzero ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin r → K), (Encodable.decode i : Option (List (J × Fin r → K))) = some ys ∧
        test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table r a E nonzero [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          let degree := Module.finrank ℚ F * groupOrder / Module.finrank ℚ K
          IsIntegral X ∧ ∃ b : U.I₀ → ℕ → ℕ,
            (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
          ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ LocallyQuasiFinite g ∧ IsOpenImmersion g ∧ IsIso g ∧
            (∀ x, ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' V x) ∧
            ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L],
              ∀ [Algebra F L] [FiniteDimensional F L] [IsScalarTower ℚ K L] [IsScalarTower ℚ F L], Module.finrank F L ≤ groupOrder →
              (∀ y : markedPoints q L, ∃ i, ∃ x : Spec (.of L) ⟶ U.X i,
                x ≫ (U.f i ≫ p) = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
                x ≫ H.maps U p families i = y.val) ∧
              Finite (markedPoints q L) ∧
              Nat.card (markedPoints q L) ≤ ∑ i, degreeMaximum degree (b i) ∧
              ∀ (W : Type) (forget : markedPoints q L → W), Function.Surjective forget →
                Finite W ∧ Nat.card W ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨i,le,early,ys,dec,pass,x,mem,run,sem,integral,b,trees,g,hg,hbase,lq,opg,iso,patches,count⟩ :=
    hilbert_decoded_joint_degree473 α field rep table a E nonzero xs valid orbit code hit
      U p q refs H u families ambient cones V ho hi hx A B f idx lift target sinj op
      inside square pureDim d hn dn targetBound componentBound models
      (Module.finrank ℚ F) groupOrder (Module.finrank ℚ K) (Module.finrank_pos (R := ℚ) (M := K))
      solvers ext geometry gt ref complexRef empty charts
  refine ⟨i,le,early,ys,dec,pass,x,mem,run,sem,integral,b,trees,g,hg,hbase,lq,opg,iso,patches,?_⟩
  intro L _ _ _ _ _ _ _ _ hL
  apply count L
  rw [Nat.mul_comm, Module.finrank_mul_finrank ℚ K L, ← Module.finrank_mul_finrank ℚ F L]
  exact Nat.mul_le_mul_left _ hL

#print axioms hilbert_decoded_tower_degree473
end Q473Plus.Effect.Payload
