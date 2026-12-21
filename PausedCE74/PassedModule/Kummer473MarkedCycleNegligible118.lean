import Kummer473ResidueDegree83
namespace Q473.Kummer473
open AlgebraicGeometry Finset Filter Topology
open scoped Classical

theorem markedCycleNegligible118 {K : Type} [Field K]
    (C : ℕ → Scheme.{0}) [∀ n, ∀ x : C n, Algebra K ((C n).residueField x)]
    (marks : ∀ n, Finset (C n)) (e : ∀ n, C n → ℕ) (degree : ℕ → ℕ)
    (powers : Finset ℕ) (bound : ℕ → ℕ → ℕ)
    (control : ∀ n, (∑ x ∈ marks n,
      e n x * Module.finrank K ((C n).residueField x)) ≤ ∑ m ∈ powers, bound n m)
    (small : ∀ m ∈ powers, Tendsto (fun n => (bound n m : ℝ) / degree n)
      atTop (𝓝 0)) :
    Tendsto (fun n => ((∑ x ∈ marks n,
      e n x * Module.finrank K ((C n).residueField x) : ℕ) : ℝ) / degree n)
      atTop (𝓝 0) := by
  have hs : ∀ t : Finset ℕ, t ⊆ powers →
      Tendsto (fun n => ∑ m ∈ t, (bound n m : ℝ) / degree n) atTop (𝓝 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a t ha ih =>
      intro ht
      have h₁ := small a (ht (Finset.mem_insert_self _ _))
      have h₂ := ih (fun m hm => ht (Finset.mem_insert_of_mem hm))
      simpa only [Finset.sum_insert ha, zero_add] using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hs powers (fun _ h => h)) ?_ ?_
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro n
    have hn : ((∑ x ∈ marks n, e n x * Module.finrank K ((C n).residueField x) : ℕ) : ℝ) ≤
        ((∑ m ∈ powers, bound n m : ℕ) : ℝ) := Nat.cast_le.mpr (control n)
    simpa only [Nat.cast_sum, Finset.sum_div] using
      div_le_div_of_nonneg_right hn (Nat.cast_nonneg (degree n))

end Q473.Kummer473
