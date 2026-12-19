import Q473Plus.Effect.TwistUnits
namespace Q473Plus.Effect
open Filter
variable {K S J Ω X : Type} [Field K] [Field S] [Algebra K S] [Fintype J]
    [Encodable J] [DecidableEq J] [DecidableEq S] {r : ℕ → ℕ}
    (A : J → Subalgebra K S) [∀ j, Algebra.FiniteType K (A j)]
    (enum : ∀ j, ℕ → A j) (onto : ∀ j, Function.Surjective (enum j))
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

include onto in
theorem cover_eventual (h t : J → Sˣ)
    (w : ∀ b, Fin (r b) → S × (∀ j, A j))
    (span : ∀ b : ℕ, tupleSpace A h t (b,-1) = Submodule.span K (Set.range (w b)))
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j)) :
    ∀ᶠ b in atTop, ∃ k, coverCode A enum (w b) k = true := by
  filter_upwards [units] with b hb
  apply (coverCode_spec A enum (AlgebraicClosure K) onto (w b)).mpr
  rintro j ⟨v,hv⟩
  obtain ⟨s,hs,hu⟩ := hb j
  rw [span] at hs
  obtain ⟨i,hi⟩ := (test_sections (w b) (tupleEval A j v)).mp ⟨s,hs,(hu.map v).ne_zero⟩
  exact hi (hv i)

include onto in
theorem cover_sound (i : X → J) (ev : ∀ x, A (i x) →ₐ[K] Ω) {n : ℕ}
    (w : Fin n → S × (∀ j, A j)) (hc : ∃ k, coverCode A enum w k = true) :
    ∀ x, ∃ q, tupleEval A (i x) (ev x) (w q) ≠ 0 := by
  intro x
  by_contra! bad
  exact (coverCode_spec A enum Ω onto w).mp hc (i x) ⟨ev x,bad⟩
end Q473Plus.Effect
