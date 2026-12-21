import Q473HilbertChainUniversal
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

theorem hilbertClosedChainMap473 {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T0Space A] [T0Space B] [QuasiSober B] {d : ℕ}
    (e : A → B) (he : Continuous e) (inj : Function.Injective e)
    (x : Fin (d + 1) → A) (hx : StrictMono x) :
    ∃ chain : Fin (d + 1) → IrreducibleCloseds B, StrictMono chain := by
  have em : Monotone e := by
    intro a b hab
    exact Specializes.map hab he
  have strict : StrictMono (e ∘ x) := (em.strictMono_of_injective inj).comp hx
  exact ⟨_, (irreducibleSetEquivPoints (α := B)).symm.strictMono.comp strict⟩

theorem hilbert_point_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (rank : Y → Fin (d + 1))
    (mono : StrictMono rank)
    (chains : ∀ W : irreducibleComponents X,
      ∃ (B : Scheme.{0}) (j : B ⟶ X), IsClosedImmersion j ∧ Set.range j = W.val ∧
        ∃ x : Fin (d + 1) → B, StrictMono x)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃ A : H.Family p, (∀ i, H.familyAlong473 A (U.f i) = families i) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      (H.classify p A).val = g ∧
      (∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K)) (B : H.Family t),
        ∃! h : T ⟶ X, h ≫ p = t ∧
          (H.classify _ (H.familyAlong473 A h)).val = (H.classify t B).val) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        Function.Bijective (fun z : markedPoints p L => H.fibre A z) := by
  refine hilbert_chain_universal473 U p q refs H u families
    (rank ∘ (irreducibleSetEquivPoints (α := Y)))
    (mono.comp (irreducibleSetEquivPoints (α := Y)).strictMono) ?_
    α field rep valid orbit D ok ambient embedded
  intro W
  obtain ⟨B, j, hj, image, x, hx⟩ := chains W
  letI : IsClosedImmersion j := hj
  let e : B → W.val := fun b => ⟨j b, by rw [← image]; exact ⟨b, rfl⟩⟩
  have he : Continuous e := j.continuous.subtype_mk _
  have inj : Function.Injective e := by
    intro a b hab
    exact j.isEmbedding.injective (congrArg Subtype.val hab)
  exact hilbertClosedChainMap473 e he inj x hx

#print axioms hilbert_point_universal473
end Q473Plus.Effect.Payload
