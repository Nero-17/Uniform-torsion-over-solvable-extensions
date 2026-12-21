import Q473HilbertEmbeddedGlue
import ClassIso
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_embedded_orbit_open473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsIntegral X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] (refs : SchemeCitations) [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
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
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Injective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      LocallyQuasiFinite g ∧ IsOpenImmersion g ∧ IsIso g := by
  obtain ⟨g, ⟨hg,hp,bij,geom⟩, _⟩ := hilbert_embedded_orbit_glued473 U p q H u families
    α field rep valid orbit D ok zero hz ambient embedded data classes
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties p q g hp
  letI : LocallyOfFiniteType g := ft
  have lq : LocallyQuasiFinite g := LocallyQuasiFinite.of_injective bij.1
  have iso : IsIso g := by
    apply classifying_iso g q refs
    intro L _ _ _
    constructor
    · intro x y h
      apply Subtype.ext
      exact (geom L).1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := (geom L).2 y.val
      refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
      change x ≫ g = y.val at hx
      rw [← Category.assoc, hx]
      exact y.property
  letI : IsIso g := iso
  exact ⟨g,hg,hp,fun F _ _ => (geom F).1,lq,inferInstance,iso⟩

end Q473Plus.Effect.Payload
