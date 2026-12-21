import SamplesEmptyCanonical
import Q473SamplesBaseBound
import Q473SamplesAvoidLift

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query

theorem Stage.samplesEmptyStage {K : Type} [Field K] [CharZero K] {a : Ranked K}
    (s : Stage a 0) (h : s.Valid)
    {r p : ℕ} (graph : Query K (Fin r ⊕ Fin p))
    (target exception : Set (Fin r → AlgebraicClosure K))
    (cover : ∀ w : Fin r → K, algebraMap K (AlgebraicClosure K) ∘ w ∈ target →
      algebraMap K (AlgebraicClosure K) ∘ w ∈ exception)
    (encode : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∈ s.V 0 →
      ∃ x : Fin p → K, ∃! y : Fin r → AlgebraicClosure K,
        Atlas.Query.holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)))
    (off : ∀ (x : Fin p → K) (y : Fin r → AlgebraicClosure K),
      Atlas.Query.holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)) →
      y ∈ target ∧ y ∉ exception)
    (B : ℕ)
    (recBound : ∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) :
    ∀ m, a.family.occurs m → m ≤ B := by
  exact projection_bound_empty_canonical a.family s.V
    (sample_avoid_normalized a.family 0 (s.V 0) graph target exception cover encode off)
    B (s.samplesBaseBound h B recBound)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query

theorem Stage.samplesEmptyStage_no_one {K : Type} [Field K] [CharZero K] {a : Ranked K}
    (s : Stage a 0) (h : s.Valid)
    {r p : ℕ} (graph : Query K (Fin r ⊕ Fin p))
    (target exception : Set (Fin r → AlgebraicClosure K))
    (cover : ∀ w : Fin r → K, algebraMap K (AlgebraicClosure K) ∘ w ∈ target →
      algebraMap K (AlgebraicClosure K) ∘ w ∈ exception)
    (encode : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∈ s.V 0 →
      ∃ x : Fin p → K, ∃! y : Fin r → AlgebraicClosure K,
        Atlas.Query.holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)))
    (off : ∀ (x : Fin p → K) (y : Fin r → AlgebraicClosure K),
      Atlas.Query.holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)) →
      y ∈ target ∧ y ∉ exception)
    (recBound : ∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ 0) :
    ¬ a.family.occurs 1 := by
  intro hm
  exact Nat.not_succ_le_zero 0
    (s.samplesEmptyStage h graph target exception cover encode off 0 recBound 1 hm)

#print axioms Stage.samplesEmptyStage
#print axioms Stage.samplesEmptyStage_no_one
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

