import Dimension90
import SamplesFiniteTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query

theorem reachableSeedForest91 {α R : Type} {p r n : ℕ}
    {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}
    (tag : Option (Fin n) → α) {rel : α → α → Prop} (wf : WellFounded rel)
    (reach : α → Prop) (root : ∀ i, reach (tag i))
    (children : α → Finset α)
    (closed : ∀ x, reach x → ∀ y ∈ children x, reach y)
    (drop : ∀ x, reach x → ∀ y ∈ children x, rel y x)
    (check : ∀ x, reach x →
      (∃ d, solve (fibreLeaf one (chart x) d) = true) ∨
      ∃ y ∈ children x, ∃ z ∈ children x,
        solve (splitQuery one (chart x) (chart y) (chart z)) = true) :
    ∀ i, SeedChartTree one solve chart (tag i) := by
  obtain ⟨height, descend, _, _⟩ :=
    FiniteProof.Strat22.reachableHeight90 wf reach children closed drop
  suffices aux : ∀ k : ℕ, ∀ x, reach x → height x = k →
      SeedChartTree one solve chart x from fun i => aux _ _ (root i) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx eq
    rcases check x hx with ⟨d, ok⟩ | ⟨y, hy, z, hz, ok⟩
    · exact .leaf x d ok
    obtain ⟨ry, dy⟩ := descend x hx y hy
    obtain ⟨rz, dz⟩ := descend x hx z hz
    rw [eq] at dy dz
    exact .split x y z ok (ih _ dy y ry rfl) (ih _ dz z rz rfl)

#print axioms reachableSeedForest91
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
