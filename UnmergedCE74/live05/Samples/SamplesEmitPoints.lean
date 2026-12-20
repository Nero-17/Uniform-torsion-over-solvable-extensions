import FiberStageAppend
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.emit_points_bad_bound {K : Type} [Field K] {a : Ranked K} {n : ℕ}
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
    ((Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)).card ≤
      (FiniteProof.bound (readPlans (parseCode verify)) tag
        (emit_code verify tag u t yes below)).val := by
  exact checkedPlans (parseCode verify) occ (parse_local verify occ safe) tag
    (emit_code verify tag u t yes below) _ (root _ (s.appendBadActual h points hb xs hi good))

#print axioms Stage.emit_points_bad_bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
