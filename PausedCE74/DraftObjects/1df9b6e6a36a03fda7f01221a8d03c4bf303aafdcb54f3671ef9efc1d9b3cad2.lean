import SamplesReachablePlans65
import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
open Atlas

theorem stageChartRoots75 {R k Ω α β : Type} [Field k] [Field Ω] [Algebra k Ω]
    [DecidableEq α] [Encodable α] {p r : ℕ}
    (c : R → k) (chart : α → Query R (Fin r ⊕ Fin p))
    (parse : ℕ → Option (α × List (Strata α))) (label : β → α)
    (rel : β → β → Prop) (wf : WellFounded rel)
    (step : ∀ x, ∃ j ps, parse j = some (label x, ps) ∧
      ∀ t ∈ ps.flatMap support, ∃ y, rel y x ∧ label y = t)
    (safe : ∀ j a ps, parse j = some (a,ps) → ∀ m, chartOccurs c chart Ω a m →
      ∃ q ∈ ps, Q473Plus.Effect.Represents (fun t d => d = 0 ∨ chartOccurs c chart Ω t d) q m)
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (node : Option (Fin n) → β)
    (coordinates : ∀ i b, (s.actualLabels h (some i)).family.valid b →
      ∃ (x : Fin p → Ω) (v : (s.actualLabels h (some i)).family.points b ↪ (Fin r → Ω)),
        ∀ y, Atlas.Query.holds c (chart (label (node i))) (Sum.elim (v y) x)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans parse) (label (node i), d),
      let cost := fun i => (FiniteProof.bound (readPlans parse) (label (node i)) (trees i)).val
      ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
        (points : Fin m ↪ a.family.points b), a.family.valid b →
        ∀ xs : List ℕ, xs.length < n →
          max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i))) < m →
          a.family.powers.good s.V points xs.reverse →
          ∃ j : Fin m, a.family.powers.good s.V points (j.val :: xs.reverse) := by
  classical
  have roots : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (label (node i)) m := by
    rintro i m ⟨b,hb,⟨points⟩⟩
    obtain ⟨x,v,hv⟩ := coordinates i b hb
    exact ⟨x, v ∘ points, v.injective.comp points.injective, fun j => hv (points j)⟩
  obtain ⟨trees,_,descend⟩ :=
    reachableStageRoots65 parse label rel wf step (chartOccurs c chart Ω) safe s h node roots
  refine ⟨trees, ?_⟩
  let cost := fun i => (FiniteProof.bound (readPlans parse) (label (node i)) (trees i)).val
  dsimp only
  intro b m points hb xs hi large good
  have cap : Finset.univ.sup cost ≤ max (cost none)
      (Finset.univ.sup (fun i : Fin n => cost (some i))) := by
    refine Finset.sup_le ?_
    intro i _
    cases i with
    | none => exact le_max_left _ _
    | some j => exact (Finset.le_sup (f := fun t : Fin n => cost (some t))
          (Finset.mem_univ j)).trans (le_max_right _ _)
  by_contra blocked
  exact descend points hb xs hi (lt_of_le_of_lt cap large)
    (fun j hj => blocked ⟨j,hj⟩) good

#print axioms stageChartRoots75
end Q473Plus.Effect.FiniteProof

