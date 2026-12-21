import Q473HilbertJointDirect
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_direct_marked473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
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
    ∃! g : X ⟶ Y, ((∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      ∃! M : Option (Fin (d+d)) → (X ⟶ Z),
        (∀ i k, U.f i ≫ M k = localMark i k) ∧ (∀ k, M k ≫ u = g) ∧
        M none = g ≫ zero ∧ ∀ k, M (some k) = g ≫ marks k := by
  obtain ⟨g, hclass, uniq⟩ := hilbert_joint_direct473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  refine ⟨g, ⟨hclass, ?_⟩, fun g' hg' => uniq g' hg'.1⟩
  let M : Option (Fin (d+d)) → (X ⟶ Z) := fun k =>
    Option.elim k (g ≫ zero) (fun j => g ≫ marks j)
  have loc : ∀ i k, U.f i ≫ M k = localMark i k := by
    intro i k
    cases k with
    | none =>
      change U.f i ≫ g ≫ zero = localMark i none
      rw [← Category.assoc, hclass.1 i, origin]
    | some k =>
      change U.f i ≫ g ≫ marks k = localMark i (some k)
      rw [← Category.assoc, hclass.1 i, readMark]
  refine ⟨M, ⟨loc, ?_, rfl, fun _ => rfl⟩, ?_⟩
  · intro k
    cases k with
    | none =>
      change (g ≫ zero) ≫ u = g
      rw [Category.assoc, hz, Category.comp_id]
    | some k =>
      change (g ≫ marks k) ≫ u = g
      rw [Category.assoc, hm, Category.comp_id]
  · intro M' hM
    funext k
    apply U.hom_ext
    intro i
    exact (hM.1 i k).trans (loc i k).symm

#print axioms hilbert_joint_direct_marked473
end Q473Plus.Effect.Payload
