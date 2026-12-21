import Q473HilbertClosedChainUniversal
import Q473Plus.Effect.ClosedSupport
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

theorem hilbert_chart_dimension_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0})
    (bound : ∀ i, topologicalKrullDim (V.X i) ≤ d)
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
  refine hilbert_closed_chain_universal473 U p q refs H u families (d := d) V ?_ chains
    α field rep valid orbit D ok ambient embedded
  intro i n c hc
  let s : LTSeries (IrreducibleCloseds (V.X i)) :=
    { length := n
      toFun := (irreducibleSetEquivPoints (α := V.X i)).symm ∘ c
      step := fun j => (irreducibleSetEquivPoints (α := V.X i)).symm.strictMono
        (hc Fin.castSucc_lt_succ) }
  have lower : (n : WithBot ℕ∞) ≤ topologicalKrullDim (V.X i) :=
    le_iSup (fun t : LTSeries (IrreducibleCloseds (V.X i)) => (t.length : WithBot ℕ∞)) s
  have hnd : (n : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := lower.trans (bound i)
  have hfinite : (n : ℕ∞) ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp hnd
  exact ENat.coe_le_coe.mp hfinite

#print axioms hilbert_chart_dimension_universal473
end Q473Plus.Effect.Payload
