import Q473HilbertJointDirectMarked
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_marked_inverse473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] (refs : SchemeCitations) [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    (d : ℕ) (zero : Y ⟶ Z) (hz : zero ≫ u = 𝟙 Y)
    (marks : Fin (d+d) → (Y ⟶ Z)) (hm : ∀ k, marks k ≫ u = 𝟙 Y)
    (localMark : ∀ i, Option (Fin (d+d)) → (U.X i ⟶ Z))
    (origin : ∀ i, localMark i none = H.maps U p families i ≫ zero)
    (readMark : ∀ i k, localMark i (some k) = H.maps U p families i ≫ marks k) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧
      LocallyQuasiFinite g ∧ IsOpenImmersion g ∧
      ∃ iso : IsIso g, letI := iso
      ∃! M : Option (Fin (d+d)) → (X ⟶ Z),
        (∀ i k, U.f i ≫ M k = localMark i k) ∧ (∀ k, M k ≫ u = g) ∧
        inv g ≫ M none = zero ∧ ∀ k, inv g ≫ M (some k) = marks k := by
  obtain ⟨g, hg, hp, _, lq, op, iso⟩ :=
    hilbert_joint_direct_open473 U p q refs H u families α field rep valid orbit D ok ambient embedded
  obtain ⟨f, ⟨hf, hmarks⟩, _⟩ :=
    hilbert_joint_direct_marked473 U p q H u families α field rep valid orbit D ok ambient embedded
      d zero hz marks hm localMark origin readMark
  have same : f = g := by
    apply U.hom_ext
    intro i
    exact (hf.1 i).trans (hg i).symm
  subst f
  letI : IsIso g := iso
  obtain ⟨M, ⟨loc, projection, unitEq, markEq⟩, _⟩ := hmarks
  refine ⟨g, hg, hp, lq, op, iso, M, ⟨loc, projection, ?_, ?_⟩, ?_⟩
  · rw [unitEq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · intro k
    rw [markEq k, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · intro M' hM
    funext k
    apply U.hom_ext
    intro i
    exact (hM.1 i k).trans (loc i k).symm

#print axioms hilbert_joint_marked_inverse473
end Q473Plus.Effect.Payload
