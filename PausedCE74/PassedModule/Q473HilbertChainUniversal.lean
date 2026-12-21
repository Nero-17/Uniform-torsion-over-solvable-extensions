import Q473HilbertBranchChains
import Q473HilbertUniversalAlong
import Q473HilbertFamilyOrdered
import Q473HilbertJointCoordinateCount
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_chain_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (rank : IrreducibleCloseds Y → Fin (d + 1)) (mono : StrictMono rank)
    (chains : ∀ W : irreducibleComponents X,
      ∃ chain : Fin (d + 1) → IrreducibleCloseds W.val, StrictMono chain)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃ A : H.Family p, (∀ i, H.familyAlong473 A (U.f i) = families i) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      (H.classify p A).val = g ∧
      (∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K)) (B : H.Family t),
        ∃! h : T ⟶ X, h ≫ p = t ∧
          (H.classify _ (H.familyAlong473 A h)).val = (H.classify t B).val) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        Function.Bijective (fun z : markedPoints p L => H.fibre A z) := by
  obtain ⟨g₀, ⟨localMaps, base, bij, geom⟩, _⟩ := hilbert_joint_direct473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  letI : LocallyOfFiniteType g₀ := (hilbert_map_properties p q g₀ base).2.2
  haveI : IsIntegral X := hilbertBranchChains473 g₀ bij rank mono chains
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties p q g₀ base
  letI : LocallyQuasiFinite g₀ := LocallyQuasiFinite.of_injective bij.1
  have iso : IsIso g₀ := by
    apply classifying_iso g₀ q refs
    intro L _ _ _
    constructor
    · intro x y h
      apply Subtype.ext
      exact (geom L).1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := (geom L).2 y.val
      refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
      change x ≫ g₀ = y.val at hx
      rw [← Category.assoc, hx]
      exact y.property
  letI : IsIso g₀ := iso
  obtain ⟨A, glued, _⟩ := H.glueFamilies473 U p families g₀ localMaps base
  have eq := H.familyFromCharts473 U p families A glued g₀ localMaps
  exact ⟨A, glued, g₀, localMaps, base, iso, eq,
    fun _ t B => H.universalAlong473 A g₀ base eq t B,
    fun L _ _ => H.universalFibre473 A g₀ base eq L⟩

#print axioms hilbert_chain_universal473
end Q473Plus.Effect.Payload
