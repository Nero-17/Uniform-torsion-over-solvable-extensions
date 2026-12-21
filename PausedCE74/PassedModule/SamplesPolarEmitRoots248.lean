import SamplesPolarParseStep247
import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Machine Atlas

theorem polarEmitRoots248 {K Label β : Type} [Field K] [Encodable Label] [DecidableEq Label]
    {p r N : ℕ} (solve : Query K Empty → Bool) (chart : Label → Query K (Fin r ⊕ Fin p))
    (label : β → Label) (relation : β → β → Prop) (wf : WellFounded relation)
    (u : β → Instruction Label) (t : β → ℕ)
    (yes : ∀ x, chartCheck (1 : K) solve chart (label x) (u x) (t x) = true)
    (children : ∀ x c, c ∈ (plans (u x)).flatMap support →
      ∃ y, relation y x ∧ label y = c)
    (node : Option (Fin N) → β) :
    ∀ i, ∃ n, Derives (readPlans (parseCode (chartCheck (1 : K) solve chart))) (label (node i),n) := by
  have derive : ∀ x, ∃ n, Derives
      (readPlans (parseCode (chartCheck (1 : K) solve chart))) (label x,n) := by
    intro x
    refine wf.induction (C := fun y => ∃ n, Derives
      (readPlans (parseCode (chartCheck (1 : K) solve chart))) (label y,n)) x ?_
    intro a ih
    refine emit_code (chartCheck (1 : K) solve chart) (label a) (u a) (t a) (yes a) ?_
    intro c hc
    obtain ⟨y,hy,he⟩ := children a c hc
    rw [← he]
    exact ih y hy
  exact fun i => derive (node i)

#print axioms polarEmitRoots248
end Q473Plus.Effect.FiniteProof
