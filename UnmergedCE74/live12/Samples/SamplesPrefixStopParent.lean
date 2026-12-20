import SamplesPrefixStop
import SamplesEmptyPrefixActualBase
import FiberStageAllPrefixes
import AtlasPowerChildren

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.prefixStopParent {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∃ cost : Option (Fin n) → ℕ,
      (∀ i m, (s.realizedBranch h i).val.family.occurs m → m ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        k ≤ Finset.univ.sup cost ∧
        ¬ Finset.univ.sup cost < k ∧
        (((a.family.powers.basePart s.V).valid b ∧
          (s.actualLabels h (some none)).family.occurs k ∧ k ≤ cost none) ∨
          ∃ (ys : List ℕ) (hy : ys.length < n),
            a.family.powers.good s.V points ys.reverse ∧
            (∀ x < k, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
            (s.actualLabels h (some (some ⟨ys.length, hy⟩))).family.occurs k ∧
            k ≤ cost (some ⟨ys.length, hy⟩)) := by
  classical
  have bounds (i : Option (Fin n)) : ∃ M : ℕ, ∀ m,
      (s.realizedBranch h i).val.family.occurs m → m ≤ M := by
    apply ih _ (s.realizedBranch h i).property
    cases i with
    | none => exact Stage.atlasBase ha s h
    | some i => exact Stage.atlasPower ha s h i
  obtain ⟨cost, hc⟩ := Classical.axiomOfChoice bounds
  refine ⟨cost, hc, ?_⟩
  intro b k points hb
  by_cases g : a.family.powers.good s.V points ([] : List ℕ).reverse
  · obtain ⟨ys, hy, _, gy, stop, occ⟩ :=
      s.prefixStop h points hb avoid [] (Nat.zero_le n) g
    have le := hc (some ⟨ys.length, hy⟩) k occ
    have bound := le.trans (Finset.le_sup (f := cost) (Finset.mem_univ _))
    exact ⟨bound, not_lt_of_ge bound, Or.inr ⟨ys, hy, gy, stop, occ, le⟩⟩
  · obtain ⟨valid, occ⟩ := s.emptyPrefix_actualBase h hb points g
    have le := hc none k occ
    have bound := le.trans (Finset.le_sup (f := cost) (Finset.mem_univ _))
    exact ⟨bound, not_lt_of_ge bound, Or.inl ⟨valid, occ, le⟩⟩

#print axioms Stage.prefixStopParent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
