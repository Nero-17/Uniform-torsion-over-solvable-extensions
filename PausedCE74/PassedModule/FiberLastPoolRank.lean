import SamplesRankPoints
import FiberStageFullPool
import SamplesEmitPoints
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.lastPoolRank {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (last : xs.length + 1 = n)
    (good : a.family.powers.good s.V points xs.reverse)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool) (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ m, occ x m → sampleCheck occ m u)
    (tag : α)
    (root : ∀ m, (s.actualLabels h (some (some ⟨xs.length, by omega⟩))).family.occurs m →
      occ tag m)
    (u : Instruction α) (t : ℕ) (yes : verify tag u t = true)
    (below : ∀ y ∈ (plans u).flatMap support,
      ∃ d, Derives (readPlans (parseCode verify)) (y,d)) :
    let i : Fin n := ⟨xs.length, by omega⟩
    (Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse) = Finset.range k ∧
    (∀ x ∈ xs, ¬ a.family.powers.good s.V points (x :: xs.reverse)) ∧
    (s.actualLabels h (some (some i))).family.occurs k ∧
    (∃ M, (∀ m, (s.actualLabels h (some (some i))).family.occurs m → m ≤ M) ∧ k ≤ M) ∧
    k ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag
      (emit_code verify tag u t yes below)).val := by
  intro i
  have hi : xs.length < n := by omega
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  have blocked : ∀ x : Fin k, ¬ a.family.powers.good s.V points (x.val :: xs.reverse) := by
    rintro x ⟨valid, hit⟩
    have len : (x.val :: xs.reverse).length = n := by simpa using last
    exact top _ len (a.family.powers.tuple points (x.val :: xs.reverse) valid).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (x.val :: xs.reverse) valid).property, hb.1]) hit
  obtain ⟨full, _, actual, _⟩ := s.fullBadPoolActual h points hb xs hi good
  have eq := full.mpr blocked
  have child := actual eq
  obtain ⟨cost, bound, _⟩ := s.rankPointsAvoid h ha ih
  refine ⟨eq, ?_, child, ⟨cost i, bound i, bound i k child⟩, ?_⟩
  · intro x hx
    obtain ⟨valid, _⟩ := good
    exact blocked ⟨x, valid x (by simpa using hx)⟩
  · have le := s.emit_points_bad_bound h points hb xs hi good verify occ safe tag root u t yes below
    rw [eq, Finset.card_range] at le
    exact le

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
