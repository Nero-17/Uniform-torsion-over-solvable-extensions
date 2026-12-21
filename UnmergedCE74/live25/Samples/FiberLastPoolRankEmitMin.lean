import FiberLastPoolRank
import SamplesRankPoints
import FiberStageFullPool
import SamplesEmitPoints
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.lastPoolRankEmitMin {K : Type} [Field K] {a : Ranked K} {n : ℕ}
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
    (∃ M, (∀ m, (s.actualLabels h (some (some i))).family.occurs m → m ≤ M) ∧
      k ≤ min M (FiniteProof.bound (readPlans (parseCode verify)) tag
        (emit_code verify tag u t yes below)).val) := by
  intro i
  obtain ⟨full, repeated, child, ⟨M, estimate, rankLe⟩, emitLe⟩ :=
    s.lastPoolRank h ha ih avoid points hb xs last good verify occ safe tag root u t yes below
  exact ⟨full, repeated, child, ⟨M, estimate, le_min rankLe emitLe⟩⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
