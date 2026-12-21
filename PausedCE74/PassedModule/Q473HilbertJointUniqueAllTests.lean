import HilbertPointEquality
import HilbertOverlap
import HilbertGlue
import Q473HilbertJointOverlap
import Q473HilbertUniversalGlueBase
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_unique_all_tests473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃! A : H.Family p, ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K))
      (i : U.I₀) (v : T ⟶ U.X i) (hv : v ≫ U.f i ≫ p = t),
      H.pullClass473 A (v ≫ U.f i) (by rw [Category.assoc, hv] : (v ≫ U.f i) ≫ p = t) =
        H.pullClass473 (families i) v hv := by
  obtain ⟨g, ⟨hg, hp⟩, unique⟩ := hilbert_joint_overlap_glued473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  let A : H.Family p := (H.classify p).symm ⟨g, hp⟩
  have hA : (H.classify p A).val = g := by
    dsimp only [A]
    rw [Equiv.apply_symm_apply]
  refine ⟨A, ?_, ?_⟩
  · intro T t i v hv
    apply (H.classify t).injective
    apply Subtype.ext
    rw [H.pullClass473_val, hA, H.identityAtlasBase473 U families g hg i v hv]
  · intro B hB
    apply (H.classify p).injective
    apply Subtype.ext
    rw [hA]
    refine unique _ ⟨?_, (H.classify p B).property⟩
    intro i
    have eq := congrArg (fun C : H.Family (U.f i ≫ p) =>
      (H.classify (U.f i ≫ p) C).val)
      (hB (U.X i) (U.f i ≫ p) i (𝟙 (U.X i)) (Category.id_comp _))
    try dsimp only at eq
    rw [H.pullClass473_val, H.pullClass473_val, Category.id_comp, Category.id_comp] at eq
    exact eq
end Q473Plus.Effect.Payload
