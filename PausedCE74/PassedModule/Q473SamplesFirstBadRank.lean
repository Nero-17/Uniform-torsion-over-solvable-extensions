import SamplesEmptyPrefixActualBase
import FiberStageAllPrefixes
import AtlasPowerChildren

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.firstBadRank {K : Type} [Field K] {a : Ranked K} {n : ℕ}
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
        (((a.family.powers.basePart s.V).valid b ∧ k ≤ cost none) ∨
          ∃ i : Fin n, (s.realizedBranch h (some i)).val.family.occurs k ∧
            k ≤ cost (some i) ∧
            ∀ j : Fin n, j.val < i.val →
              ¬ (s.realizedBranch h (some j)).val.family.occurs k) := by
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
  let P := fun t : ℕ => ∃ ht : t < n,
    (s.realizedBranch h (some ⟨t, ht⟩)).val.family.occurs k
  by_cases existsBad : ∃ t, P t
  · obtain ⟨ht, occ⟩ := Nat.find_spec existsBad
    let i : Fin n := ⟨Nat.find existsBad, ht⟩
    have le := hc (some i) k occ
    refine ⟨le.trans (Finset.le_sup (f := cost) (Finset.mem_univ _)),
      Or.inr ⟨i, occ, le, ?_⟩⟩
    intro j hj hjocc
    exact Nat.find_min existsBad hj ⟨j.isLt, hjocc⟩
  · have small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k :=
      fun i occ => existsBad ⟨i.val, i.isLt, occ⟩
    have bad := s.allActualPrefixesAvoid h points hb avoid small [] (Nat.zero_le n)
    obtain ⟨valid, occ⟩ := s.emptyPrefix_actualBase h hb points bad
    have le := hc none k occ
    exact ⟨le.trans (Finset.le_sup (f := cost) (Finset.mem_univ _)), Or.inl ⟨valid, le⟩⟩

#print axioms Stage.firstBadRank
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
