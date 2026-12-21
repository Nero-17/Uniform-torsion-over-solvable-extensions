import Q473HilbertJointPureOpen
import Q473HilbertJointAllFields
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_pure_rational473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] (refs : SchemeCitations) [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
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
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (branchLower : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ W : irreducibleComponents X, g (genericPoints.ofComponent W).val = genericPoint Y →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim W.val ≤ topologicalKrullDim C.val)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X ∧ ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      ∃ hp : g ≫ q = p, ∃ iso : IsIso g, letI := iso;
      ∀ (F : Type) [Field F] [Algebra K F],
        ∃ e : markedPoints p F ≃ markedPoints q F,
          (∀ x, e x = sigmaMap p q g hp x) ∧
          (∀ y, (e.symm y).val = y.val ≫ inv g) ∧
          Nat.card (markedPoints p F) = Nat.card (markedPoints q F) := by
  obtain ⟨integral, g, ⟨hg, hp, _, _, _, _, iso⟩, _⟩ :=
    hilbert_joint_pure_open473 U p q refs H u families α field rep valid orbit D ok
      ambient embedded d hn dn models chart branchLower drop
  letI : IsIso g := iso
  refine ⟨integral, g, ⟨hg, hp, iso, ?_⟩, ?_⟩
  · intro F _ _
    let e := hilbertMarkedEquiv473 (F := F) p q g hp
    exact ⟨e, fun _ => rfl, fun _ => rfl, Nat.card_congr e⟩
  · intro f hf
    apply U.hom_ext
    intro i
    exact (hf.1 i).trans (hg i).symm

end Q473Plus.Effect.Payload
