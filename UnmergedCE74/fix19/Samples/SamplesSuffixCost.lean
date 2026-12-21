import SamplesRankExtend
import AtlasPowerLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 3200000

theorem Stage.rank_extend_suffix_cost {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :
    ∃ cost : Fin n → ℕ,
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →

        ∀ (xs : List ℕ), xs.length ≤ n → (∀ i : Fin n, xs.length ≤ i.val → cost i < k) →
          a.family.powers.good s.V points xs.reverse →
          ∃ ys : List ℕ, (∀ y ∈ ys, y < k) ∧ (xs ++ ys).length = n ∧
            a.family.powers.good s.V points (xs ++ ys).reverse := by
  obtain ⟨cost, bounds, step⟩ := s.rank_extension_exists h ha ih
  refine ⟨cost, bounds, ?_⟩
  intro b k points hb xs le large good
  suffices go : ∀ d : ℕ, ∀ zs : List ℕ, zs.length + d = n → xs.length ≤ zs.length →
      a.family.powers.good s.V points zs.reverse →
      ∃ ys : List ℕ, (∀ y ∈ ys, y < k) ∧ (zs ++ ys).length = n ∧
        a.family.powers.good s.V points (zs ++ ys).reverse by
    exact go (n - xs.length) xs (by omega) (Nat.le_refl _) good
  intro d
  induction d with
  | zero =>
    intro zs len hsize hg
    exact ⟨[], by simp, by simpa using len, by simpa using hg⟩
  | succ d recStep =>
    intro zs len hsize hg
    have lt : zs.length < n := by omega
    have small : cost ⟨zs.length, lt⟩ < k :=
      large ⟨zs.length, lt⟩ hsize
    obtain ⟨x, hx, nextGood⟩ := step b k points hb zs lt hg small
    obtain ⟨ys, hys, size, top⟩ := recStep (zs ++ [x])
      (by simp only [List.length_append, List.length_singleton]; omega) (by simp only [List.length_append, List.length_singleton]; omega) nextGood
    refine ⟨x :: ys, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Finset.mem_range.mp hx
      · exact hys y hy'
    · simpa only [List.append_assoc, List.singleton_append] using size
    · simpa only [List.append_assoc, List.singleton_append] using top

#print axioms Stage.rank_extend_suffix_cost
theorem Stage.rank_suffix_obstruction {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :
    ∃ cost : Fin n → ℕ,
      (∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i) ∧
      ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
        (points : Fin k ↪ a.family.points b), a.family.valid b →

        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) →
        ∀ xs : List ℕ, xs.length ≤ n → a.family.powers.good s.V points xs.reverse →
          ∃ i : Fin n, xs.length ≤ i.val ∧ k ≤ cost i := by
  obtain ⟨cost, bounds, extend⟩ := s.rank_extend_suffix_cost h ha ih
  refine ⟨cost, bounds, ?_⟩
  intro b k points hb avoid
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  intro xs le good
  by_contra! large
  obtain ⟨ys, _, len, mem, hit⟩ := extend b k points hb xs le large good
  exact top _ (by simpa only [List.length_reverse] using len : (xs ++ ys).reverse.length = n)
      (a.family.powers.tuple points (xs ++ ys).reverse mem).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (xs ++ ys).reverse mem).property, hb.1]) hit
#print axioms Stage.rank_suffix_obstruction
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


