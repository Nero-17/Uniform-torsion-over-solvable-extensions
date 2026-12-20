import FiberStageFullPool
import SamplesEmitPoints
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.emit_points_full_pool {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (good : a.family.powers.good s.V points xs.reverse)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ m, occ x m → sampleCheck occ m u)
    (tag : α)
    (root : ∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m →
      occ tag m)
    (u : Instruction α) (t : ℕ) (yes : verify tag u t = true)
    (below : ∀ y ∈ (plans u).flatMap support,
      ∃ d, Derives (readPlans (parseCode verify)) (y,d)) :
    let bad := (Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)
    (∀ x ∈ xs, x ∈ bad ↔ ¬ a.family.powers.good s.V points (x :: xs.reverse)) ∧
    ((∀ x : Fin k, ¬ a.family.powers.good s.V points (x.val :: xs.reverse)) →
      (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs k ∧
      k ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag
        (emit_code verify tag u t yes below)).val) := by
  intro bad
  obtain ⟨iffFull, _, actual, repeated⟩ := s.fullBadPoolActual h points hb xs hi good
  refine ⟨repeated, ?_⟩
  intro blocked
  have full := iffFull.mpr blocked
  refine ⟨actual full, ?_⟩
  have bound := s.emit_points_bad_bound h points hb xs hi good verify occ safe tag root u t yes below
  rw [full, Finset.card_range] at bound
  exact bound

#print axioms Stage.emit_points_full_pool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
