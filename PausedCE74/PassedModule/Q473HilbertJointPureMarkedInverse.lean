import Q473HilbertJointPureOpen
import Q473HilbertJointMarkedInverse
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_pure_marked_inverse473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y)))
    (rankDim : ℕ) (zero : Y ⟶ Z) (hz : zero ≫ u = 𝟙 Y)
    (marks : Fin (rankDim+rankDim) → (Y ⟶ Z)) (hm : ∀ k, marks k ≫ u = 𝟙 Y)
    (localMark : ∀ i, Option (Fin (rankDim+rankDim)) → (U.X i ⟶ Z))
    (origin : ∀ i, localMark i none = H.maps U p families i ≫ zero)
    (readMark : ∀ i k, localMark i (some k) = H.maps U p families i ≫ marks k) :
    IsIntegral X ∧ ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧
      Function.Bijective g ∧ (∀ (F : Type) [Field F] [IsAlgClosed F], Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧ LocallyQuasiFinite g ∧ IsOpenImmersion g ∧
      ∃ iso : IsIso g, letI := iso
      ∃! M : Option (Fin (rankDim+rankDim)) → (X ⟶ Z),
        (∀ i k, U.f i ≫ M k = localMark i k) ∧ (∀ k, M k ≫ u = g) ∧
        inv g ≫ M none = zero ∧ ∀ k, inv g ≫ M (some k) = marks k := by
  obtain ⟨integral, g, ⟨hg, hp, bij, geom, lq, opn, iso⟩, _⟩ :=
    hilbert_joint_pure_open473 U p q refs H u families α field rep valid orbit D ok ambient embedded
      d hn dn models chart branchLower drop
  letI : IsIntegral X := integral
  obtain ⟨f, hf, _, _, _, hiso, marked⟩ :=
    hilbert_joint_marked_inverse473 U p q refs H u families α field rep valid orbit D ok ambient embedded
      rankDim zero hz marks hm localMark origin readMark
  have same : f = g := by
    apply U.hom_ext
    intro i
    exact (hf i).trans (hg i).symm
  subst f
  exact ⟨integral, g, hg, hp, bij, geom, lq, opn, hiso, marked⟩

#print axioms hilbert_joint_pure_marked_inverse473
end Q473Plus.Effect.Payload
