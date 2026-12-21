import Q473HilbertJointDirect
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_marked473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      ∃ hp : g ≫ q = p, Function.Bijective g ∧
      (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra K F],
        Function.Bijective (fun x : markedPoints p F =>
          (⟨x.val ≫ g, by rw [Category.assoc, hp]; exact x.property⟩ : markedPoints q F)) := by
  obtain ⟨g, ⟨hg, hp, bij, geo⟩, uniq⟩ := hilbert_joint_direct473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  refine ⟨g, ⟨hg, hp, bij, geo, ?_⟩, ?_⟩
  · intro F _ _ _
    constructor
    · intro x z h
      apply Subtype.ext
      apply (geo F).1
      exact congrArg Subtype.val h
    · intro y
      obtain ⟨x, hx⟩ := (geo F).2 y.val
      change x ≫ g = y.val at hx
      have base : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
        rw [← hp, ← Category.assoc, hx]
        exact y.property
      exact ⟨⟨x, base⟩, Subtype.ext hx⟩
  · rintro f ⟨hf, hq, fb, fg, _⟩
    exact uniq f ⟨hf, hq, fb, fg⟩

end Q473Plus.Effect.Payload
