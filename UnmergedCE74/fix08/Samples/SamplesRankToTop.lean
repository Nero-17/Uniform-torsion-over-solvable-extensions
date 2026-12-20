import SamplesRankExtend
import AtlasPowerLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.rank_extend_to_top {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :
    ∃ cost : Fin n → ℕ,
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        Finset.univ.sup cost < k →
        ∀ (xs : List ℕ), xs.length ≤ n →
          a.family.powers.good s.V points xs.reverse →
          ∃ ys : List ℕ, (∀ y ∈ ys, y < k) ∧ (xs ++ ys).length = n ∧
            a.family.powers.good s.V points (xs ++ ys).reverse := by
  obtain ⟨cost, bounds, step⟩ := s.rank_extension_exists h ha ih
  refine ⟨cost, bounds, ?_⟩
  intro b k points hb large xs le good
  suffices go : ∀ d : ℕ, ∀ zs : List ℕ, zs.length + d = n →
      a.family.powers.good s.V points zs.reverse →
      ∃ ys : List ℕ, (∀ y ∈ ys, y < k) ∧ (zs ++ ys).length = n ∧
        a.family.powers.good s.V points (zs ++ ys).reverse by
    exact go (n - xs.length) xs (by omega) good
  intro d
  induction d with
  | zero =>
    intro zs len hg
    exact ⟨[], by simp, by simpa using len, by simpa using hg⟩
  | succ d recStep =>
    intro zs len hg
    have lt : zs.length < n := by omega
    have small : cost ⟨zs.length, lt⟩ < k :=
      lt_of_le_of_lt (Finset.le_sup (f := cost) (Finset.mem_univ _)) large
    obtain ⟨x, hx, nextGood⟩ := step b k points hb zs lt hg small
    obtain ⟨ys, hys, size, top⟩ := recStep (zs ++ [x])
      (by simp only [List.length_append, List.length_singleton]; omega) nextGood
    refine ⟨x :: ys, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Finset.mem_range.mp hx
      · exact hys y hy'
    · simpa only [List.append_assoc, List.singleton_append] using size
    · simpa only [List.append_assoc, List.singleton_append] using top

#print axioms Stage.rank_extend_to_top
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
