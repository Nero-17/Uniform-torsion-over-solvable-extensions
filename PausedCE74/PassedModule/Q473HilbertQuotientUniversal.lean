import CommonChartRank
import Q473HilbertChartDimensionUniversal
import Q473Plus.Effect.ClosedSupport
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

theorem hilbert_quotient_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0})
    (m : V.I₀ → ℕ) (small : ∀ i, m i ≤ d)
    (I : ∀ i, Ideal (MvPolynomial (Fin (m i)) K))
    (e : ∀ i, (V.X i) ≃ₜ PrimeSpectrum (MvPolynomial (Fin (m i)) K ⧸ I i))
    (chains : ∀ S : Closeds X, (S : Set X) ∈ irreducibleComponents X →
      ∃ (B : Scheme.{0}) (j : B ⟶ (vanishingIdeal S).subscheme), IsOpenImmersion j ∧
      ∃ x : Fin (d + 1) → B, ∀ i : Fin d,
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
  refine hilbert_chart_dimension_universal473 U p q refs H u families (d := d) V ?_ ?_
    α field rep valid orbit D ok ambient embedded
  · intro i
    refine (IsHomeomorph.topologicalKrullDim_eq _ (e i).isHomeomorph).le.trans ?_
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine (ringKrullDim_le_of_surjective (Ideal.Quotient.mk (I i))
      Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    have hn : Nat.card (Fin (m i)) ≤ d := by simpa using small i
    have he : (Nat.card (Fin (m i)) : ℕ∞) ≤ (d : ℕ∞) := ENat.coe_le_coe.mpr hn
    exact WithBot.coe_le_coe.mpr he
  · intro S hS
    obtain ⟨B, j, hj, x, hx⟩ := chains S hS
    letI : IsOpenImmersion j := hj
    refine ⟨fun k => j (x k), fun i => ⟨(hx i).1.map j.continuous, ?_⟩⟩
    exact fun h => (hx i).2 (j.isOpenEmbedding.injective h)

#print axioms hilbert_quotient_universal473
end Q473Plus.Effect.Payload
