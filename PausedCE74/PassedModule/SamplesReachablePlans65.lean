import SamplesReachablePlans53

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
variable {α β : Type} [DecidableEq α] [Encodable α]
variable (parse : ℕ → Option (α × List (Strata α))) (label : β → α)
    (r : β → β → Prop) (wf : WellFounded r)
    (step : ∀ x, ∃ j ps, parse j = some (label x, ps) ∧
      ∀ c ∈ ps.flatMap support, ∃ y, r y x ∧ label y = c)

include wf step in
theorem reachableNodePlans65 (x : β) :
    ∃ d, Derives (readPlans parse) (label x, d) := by
  refine wf.induction (C := fun y => ∃ d, Derives (readPlans parse) (label y, d)) x ?_
  intro a ih
  obtain ⟨j, ps, ok, links⟩ := step a
  refine joinPlans parse j (label a) ps ok ?_
  intro c hc
  obtain ⟨y, hy, eq⟩ := links c hc
  rw [← eq]
  exact ih y hy

include wf step in
theorem reachableStageRoots65
    (occurs : α → ℕ → Prop)
    (safe : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Q473Plus.Effect.Represents (fun c m => m = 0 ∨ occurs c m) p k)
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (node : Option (Fin n) → β)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occurs (label (node i)) k) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans parse) (label (node i), d),
      let M := Finset.univ.sup (fun i =>
        (FiniteProof.bound (readPlans parse) (label (node i)) (trees i)).val)
      (∀ i k, (s.actualLabels h (some i)).family.occurs k → k ≤ M) ∧
      ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        ∀ xs : List ℕ, xs.length < n → M < k →
          (∀ x : Fin k, ¬ a.family.powers.good s.V points (x.val :: xs.reverse)) →
          ¬ a.family.powers.good s.V points xs.reverse := by
  let trees := fun i => reachableNodePlans65 parse label r wf step (node i)
  let cost := fun i => (FiniteProof.bound (readPlans parse) (label (node i)) (trees i)).val
  have allRoots : ∀ i k, (s.actualLabels h (some i)).family.occurs k →
      k ≤ Finset.univ.sup cost := by
    intro i k hk
    exact (checkedPlans parse occurs safe (label (node i)) (trees i) k (root i k hk)).trans
      (Finset.le_sup (f := cost) (Finset.mem_univ i))
  refine ⟨trees, allRoots, ?_⟩
  intro b k points hb xs hi large blocked good
  obtain ⟨full,_,actual,_⟩ := s.fullBadPoolActual h points hb xs hi good
  exact (not_le_of_gt large)
    (allRoots (some ⟨xs.length,hi⟩) k (actual (full.mpr blocked)))

end Q473Plus.Effect.FiniteProof

