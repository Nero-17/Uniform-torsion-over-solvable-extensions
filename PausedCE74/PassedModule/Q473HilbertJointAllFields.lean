import Q473HilbertJointDirectOpen
import ClassSigmaInjective
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
noncomputable def hilbertMarkedEquiv473 {K F : Type} [Field K] [Field F] [Algebra K F]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) [IsIso g] (hp : g ≫ q = p) : markedPoints p F ≃ markedPoints q F where
  toFun := sigmaMap p q g hp
  invFun := sigmaMap q p (inv g) (by rw [← hp, IsIso.inv_hom_id_assoc])
  left_inv := by
    intro x
    apply Subtype.ext
    change (x.val ≫ g) ≫ inv g = x.val
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  right_inv := by
    intro y
    apply Subtype.ext
    change (y.val ≫ inv g) ≫ g = y.val
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem hilbert_joint_all_fields473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      ∃ hp : g ≫ q = p, IsIso g ∧
      ∀ (F : Type) [Field F] [Algebra K F],
        Function.Bijective (sigmaMap (F := F) p q g hp) ∧
        Nat.card (markedPoints p F) = Nat.card (markedPoints q F) := by
  obtain ⟨g, hg, hp, _, _, _, hi⟩ := hilbert_joint_direct_open473 U p q refs H u families
    α field rep valid orbit D ok ambient embedded
  letI : IsIso g := hi
  refine ⟨g, hg, hp, hi, ?_⟩
  intro F _ _
  let e := hilbertMarkedEquiv473 (F := F) p q g hp
  exact ⟨e.bijective, Nat.card_congr e⟩

end Q473Plus.Effect.Payload
