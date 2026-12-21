import Q473HilbertEmbeddedGlue
import ClassDominant
import ClassIso
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_embedded_inverse473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] [IsSeparated q] (refs : SchemeCitations) [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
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
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid)
    (dom : ∀ C : irreducibleComponents X, ∃ (i : U.I₀) (a : U.X i),
      IsGenericPoint (U.f i a) C.val ∧ H.maps U p families i a = genericPoint Y) :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ e.inv ≫ p = q ∧
      (∀ i, U.f i ≫ e.hom = H.maps U p families i) ∧
      (∀ i, H.maps U p families i ≫ e.inv = U.f i) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (a : hilbertChartPoints U p L),
        (H.classify _ (H.fibre (families a.1) a.2)).val ≫ e.inv = a.2.val ≫ U.f a.1 := by
  obtain ⟨g, ⟨hg,hp,bij,geo⟩, _⟩ := hilbert_embedded_orbit_glued473
    U p q H u families α field rep valid orbit D ok zero hz ambient embedded data classes
  haveI : IsIntegral X := by
    apply hilbert_integral_of_generic_images g bij
    intro C
    obtain ⟨i,a,ha,he⟩ := dom C
    refine ⟨U.f i a, ha, ?_⟩
    change (U.f i ≫ g) a = genericPoint Y
    rw [hg, he]
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties p q g hp
  haveI : IsIso g := by
    apply classifying_iso g q refs
    intro L _ _ _
    constructor
    · intro x y h
      apply Subtype.ext
      exact (geo L).1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := (geo L).2 y.val
      refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
      change x ≫ g = y.val at hx
      rw [← Category.assoc, hx]
      exact y.property
  have back (i : U.I₀) : H.maps U p families i ≫ inv g = U.f i := by
    rw [← hg i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨asIso g, hp, ?_, hg, back, ?_⟩
  · change inv g ≫ p = q
    rw [← hp, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · intro L _ _ a
    change (H.classify _ (H.fibre (families a.1) a.2)).val ≫ inv g = _
    rw [H.naturality, Category.assoc]
    exact congrArg (fun h : U.X a.1 ⟶ X => a.2.val ≫ h) (back a.1)

#print axioms hilbert_embedded_inverse473
end Q473Plus.Effect.Payload

