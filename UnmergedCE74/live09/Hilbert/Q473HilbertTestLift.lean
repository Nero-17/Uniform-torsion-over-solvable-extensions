import Q473HilbertEmbeddedGlue
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_embedded_test_lift473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (zero : Y ⟶ Z) (hz : zero ≫ u = 𝟙 Y) (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    {v : E ⟶ X} {r : ℕ}
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames v U F K n r orbit)
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] (b : Spec (.of F) ⟶ Spec (.of K))
        (y : Spec (.of F) ⟶ Y), y ≫ q = b →
        ∃! x : Spec (.of F) ⟶ X, x ≫ p = b ∧ x ≫ g = y := by
  obtain ⟨g, ⟨hg, hp, _, geom⟩, _⟩ :=
    hilbert_embedded_orbit_glued473 U p q H u families α field rep valid orbit D ok
      zero hz ambient embedded data classes
  refine ⟨g, hg, hp, ?_⟩
  intro F _ _ b y hy
  obtain ⟨x, hx⟩ := (geom F).2 y
  change x ≫ g = y at hx
  refine ⟨x, ⟨?_, hx⟩, ?_⟩
  · rw [← hp, ← Category.assoc, hx, hy]
  · intro z hz'
    exact (geom F).1 (hz'.2.trans hx.symm)

end Q473Plus.Effect.Payload
