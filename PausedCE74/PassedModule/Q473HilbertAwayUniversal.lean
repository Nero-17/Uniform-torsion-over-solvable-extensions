import Q473HilbertAwaySurjective
import Q473HilbertAwayDimension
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

open Q473Plus.Effect.FiniteProof.Strat23Support

theorem hilbert_away_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0})
    (B T : V.I₀ → Type) [∀ i, Finite (B i)] [∀ i, Finite (T i)]
    (E : ∀ i, List (MvPolynomial (B i ⊕ T i) K))
    (g : ∀ i, MvPolynomial (B i ⊕ T i) K)
    (small : ∀ i, Nat.card (B i ⊕ T i) ≤ d)
    (e : ∀ i, V.X i ≅ (chartFamily (E i) (g i)).X)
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
  refine hilbert_chart_dimension_universal473 U p q refs H u families (d := d) V ?_ chains
    α field rep valid orbit D ok ambient embedded
  intro i
  refine (IsHomeomorph.topologicalKrullDim_eq _ (e i).hom.homeomorph.isHomeomorph).le.trans ?_
  change topologicalKrullDim (PrimeSpectrum
    (MvPolynomial (Option (B i ⊕ T i)) K ⧸ chartIdeal (E i) (g i))) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  obtain ⟨f, hf⟩ := hilbertAwaySurjective473 (E i) (g i)
  refine (ringKrullDim_le_of_surjective f hf).trans ((hilbertAwayDimension473 (g i)).trans ?_)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]
  have he : (Nat.card (B i ⊕ T i) : ℕ∞) ≤ (d : ℕ∞) :=
    ENat.coe_le_coe.mpr (small i)
  exact WithBot.coe_le_coe.mpr he

#print axioms hilbert_away_universal473
end Q473Plus.Effect.Payload
