import Q473HilbertFirstFiniteDimensions
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_chain_dimensions1113 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (codes : ℕ → PresentationCode K n) (D : PresentationCode K n)
    (j : ℕ) (hj : codes j = D)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ))
    (ambient : ℕ)
    (charts : ∀ i ≤ j, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes i) = true →
      (∀ t < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes t) ≠ true) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (codes i)))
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
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (U.f i))
    (irr : ∀ i, IsIrreducible (Set.range (U.f i)))
    (I : U.I₀ → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (V : ∀ i, I i → Set (closure (Set.range (U.f i))))
    (op : ∀ i t, IsOpen (V i t))
    (covers : ∀ i x, ∃ t, x ∈ V i t)
    (rank : ∀ i, I i → ℕ)
    (dim : ∀ i t, topologicalKrullDim (V i t) = (rank i t : WithBot ℕ∞))
    (chains : ∀ i (n : ℕ), (n : WithBot ℕ∞) ≤ topologicalKrullDim (closure (Set.range (U.f i))) ↔
      ∃ c : Fin (n+1) → closure (Set.range (U.f i)), Function.Injective c ∧
        ∀ a b, a ≤ b → c a ⤳ c b)
    (localChains : ∀ i t (n : ℕ), n ≤ rank i t ↔
      ∃ c : Fin (n+1) → V i t, Function.Injective c ∧
        ∀ a b, a ≤ b → (c a).val ⤳ (c b).val)
    (finiteDim : ∀ i, ∃ n : ℕ, topologicalKrullDim (closure (Set.range (U.f i))) = n)
    (compare : ∀ i j, ∀ t : I i, ∃ r : I j, rank i t ≤ rank j r)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∃! g : X ⟶ Y, (∀ t, U.f t ≫ g = H.maps U p families t) ∧ g ≫ q = p ∧ IsIso g := by
  classical
  refine hilbert_first_finite_chart_dimensions1113 U p q refs H u families α field rep valid orbit
    codes D j hj semantic ambient charts d hn dn models cover irr I V op covers ?_ rank dim compare drop
  intro i opened covering
  obtain ⟨n, hn'⟩ := finiteDim i
  apply le_antisymm
  · obtain ⟨c, inj, spec⟩ := (chains i n).mp hn'.ge
    obtain ⟨t, ht⟩ := covering (c (Fin.last n))
    have inside (a : Fin (n+1)) : c a ∈ V i t :=
      (spec a (Fin.last n) (Fin.le_last a)).mem_open (opened t) ht
    have le : n ≤ rank i t := by
      apply (localChains i t n).mpr
      exact ⟨fun a => ⟨c a, inside a⟩, fun _ _ e => inj (congrArg Subtype.val e), spec⟩
    refine le_trans ?_ (le_iSup (fun r => topologicalKrullDim (V i r)) t)
    rw [hn', dim i t]
    exact_mod_cast le
  · refine iSup_le fun t => ?_
    rw [dim i t]
    obtain ⟨c, inj, spec⟩ := (localChains i t (rank i t)).mp le_rfl
    exact (chains i (rank i t)).mpr
      ⟨fun a => (c a).val, fun _ _ e => inj (Subtype.ext e), spec⟩
end Q473Plus.Effect.Payload
