import Q473HilbertPointUniversal
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

theorem hilbertAtlasRank473 {Y : Scheme.{0}} {d : ℕ} (V : Y.OpenCover.{0})
    (rank : V.I₀ → Y → Fin (d + 1))
    (strict : ∀ i, StrictMonoOn (rank i) (Set.range (V.f i))) :
    ∃ r : Y → Fin (d + 1), StrictMono r := by
  classical
  let values (x : Y) : Finset (Fin (d + 1)) :=
    Finset.univ.filter (fun v => ∃ i, x ∈ Set.range (V.f i) ∧ rank i x = v)
  have mem (x : Y) (i : V.I₀) (hi : x ∈ Set.range (V.f i)) : rank i x ∈ values x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩
  have ne (x : Y) : (values x).Nonempty := ⟨_, mem x (V.idx x) (V.covers x)⟩
  let r (x : Y) := (values x).max' (ne x)
  refine ⟨r, ?_⟩
  intro x y hxy
  have hx : r x ∈ values x := Finset.max'_mem _ _
  obtain ⟨i, hi, he⟩ := (Finset.mem_filter.mp hx).2
  have hj : y ∈ Set.range (V.f i) := by
    have hs : y ⤳ x := hxy.le
    by_contra hn
    have sub : closure ({y} : Set Y) ⊆ (Set.range (V.f i))ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hn)
        (V.f i).isOpenEmbedding.isOpen_range.isClosed_compl
    exact sub (specializes_iff_mem_closure.mp hs) hi
  rw [← he]
  exact (strict i hi hj hxy).trans_le (Finset.le_max' _ _ (mem y i hj))

theorem hilbert_atlas_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0}) (rank : V.I₀ → Y → Fin (d + 1))
    (strict : ∀ i, StrictMonoOn (rank i) (Set.range (V.f i)))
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
  obtain ⟨r, mono⟩ := hilbertAtlasRank473 V rank strict
  exact hilbert_point_universal473 U p q refs H u families r mono chains
    α field rep valid orbit D ok ambient embedded

#print axioms hilbert_atlas_universal473
end Q473Plus.Effect.Payload
