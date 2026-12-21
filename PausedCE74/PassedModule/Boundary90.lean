import SamplesFibreThreshold67
import SamplesNoValidBase

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem fibreThresholdAbsentBase90 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Fin n → ℕ)
    (fc : ∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i)

    (absent : (∀ b : Spec (CommRingCat.of K) ⟶ a.family.B,
        ¬ (a.family.powers.basePart s.V).valid b) ∨
      (∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some none)).family.B,
        ¬ (s.actualLabels h (some none)).family.valid b))
    (k : ℕ) (hk : a.family.occurs k) : ∃ i : Fin n, k ≤ cost i := by
  classical
  obtain ⟨b,hb,⟨points⟩⟩ := hk
  by_contra noIndex
  have large : ∀ i : Fin n, cost i < k :=
    fun i => Nat.lt_of_not_ge (fun le => noIndex ⟨i,le⟩)
  obtain ⟨_,valid,actual⟩ := fibreThreshold67 s h avoid cost fc points hb large
  rcases absent with geometric | realized
  · exact geometric b valid
  · exact no_valid_base_no_occurs (s.actualLabels h (some none)).family realized k actual

theorem zeroStageAbsentBase90 {K : Type} [Field K] {a : Ranked K}
    (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V 0)
    (absent : ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B,
      ¬ (a.family.powers.basePart s.V).valid b) :
    ∀ k, ¬ a.family.occurs k := by
  intro k hk
  obtain ⟨i,_⟩ := fibreThresholdAbsentBase90 s h avoid (fun _ => 0)
    (fun i => Fin.elim0 i) (Or.inl absent) k hk
  exact Fin.elim0 i

#print axioms fibreThresholdAbsentBase90
#print axioms zeroStageAbsentBase90
end Q473Plus.Effect.FiniteProof
