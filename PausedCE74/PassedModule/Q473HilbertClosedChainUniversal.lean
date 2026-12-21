import Q473HilbertLocalRank
import Q473Plus.Effect.ClosedSupport
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

theorem hilbert_closed_chain_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0})
    (bound : ∀ i (n : ℕ) (c : Fin (n + 1) → V.X i), StrictMono c → n ≤ d)
    (chains : ∀ S : Closeds X, (S : Set X) ∈ irreducibleComponents X →
      ∃ x : Fin (d + 1) → (vanishingIdeal S).subscheme, ∀ i : Fin d,
        x i.succ ⤳ x i.castSucc ∧ x i.castSucc ≠ x i.succ)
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
  obtain ⟨r, mono⟩ := hilbertOpenRank473 V d bound
  refine hilbert_point_universal473 U p q refs H u families r mono ?_
    α field rep valid orbit D ok ambient embedded
  intro W
  let S : Closeds X := ⟨W.val, isClosed_of_mem_irreducibleComponents W.val W.property⟩
  obtain ⟨x, hx⟩ := chains S W.property
  let c : LTSeries (vanishingIdeal S).subscheme :=
    { length := d
      toFun := x
      step := by
        intro i
        change x i.castSucc < x i.succ
        refine lt_of_le_of_ne ?_ ?_
        · exact (hx i).1
        · exact (hx i).2 }
  refine ⟨(vanishingIdeal S).subscheme, (vanishingIdeal S).subschemeι, inferInstance,
    ?_, x, c.strictMono⟩
  change Set.range (vanishingIdeal S).subschemeι = (S : Set X)
  rw [range_subschemeι, coe_support_vanishingIdeal]

#print axioms hilbert_closed_chain_universal473
end Q473Plus.Effect.Payload
