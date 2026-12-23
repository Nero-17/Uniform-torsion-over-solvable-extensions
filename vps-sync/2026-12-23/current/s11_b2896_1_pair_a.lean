import Mathlib

open Filter

namespace Q473.CE74

/-- Irreducibility is expressed by density of every nonempty open.
The index can be infinite. -/
theorem escaping2896 {X R : Type*} [TopologicalSpace X]
    (irr : ∀ U : Set X, IsOpen U → U.Nonempty → Dense U)
    (point : R → X) (idx : R → WithTop ℕ)
    (Z : ℕ → Set X) (closed : ∀ i, IsClosed (Z i))
    (proper : ∀ i, ((Z i)ᶜ).Nonempty)
    (enumerate : ∀ C : Set X, IsClosed C → C ≠ Set.univ → ∃ i, Z i = C)
    (unbounded : ∀ U : Set X, IsOpen U → Dense U →
      ∀ n : ℕ, ∃ r, point r ∈ U ∧ (n : WithTop ℕ) < idx r) :
    ∃ r : ℕ → R, (∀ C : Set X, IsClosed C → C ≠ Set.univ →
      ∀ᶠ n in atTop, point (r n) ∉ C) ∧
      ∀ b : ℕ, ∀ᶠ n in atTop, (b : WithTop ℕ) < idx (r n) := by
  have opens : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ i ≤ n, U ⊆ (Z i)ᶜ := by
    intro n
    induction n with
    | zero =>
      refine ⟨(Z 0)ᶜ, (closed 0).isOpen_compl, proper 0, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact Set.Subset.rfl
    | succ n ih =>
      obtain ⟨U, ho, hu, h⟩ := ih
      have hv := (closed (n+1)).isOpen_compl
      obtain ⟨x, hx, hy⟩ := (irr U ho hu).exists_mem_open hv (proper (n+1))
      refine ⟨U ∩ (Z (n+1))ᶜ, ho.inter hv, ⟨x, by constructor <;> assumption⟩, ?_⟩
      intro i hi y hy
      by_cases e : i = n+1
      · subst i
        exact hy.2
      · exact h i (by omega) hy.1
  choose U ho hu hav using opens
  choose r hr hb using fun n => unbounded (U n) (ho n) (irr _ (ho n) (hu n)) n
  refine ⟨r, ?_, ?_⟩
  · intro C hc hp
    obtain ⟨i, rfl⟩ := enumerate C hc hp
    filter_upwards [eventually_ge_atTop i] with n hn
    exact hav n i hn (hr n)
  · intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact lt_of_le_of_lt (by exact_mod_cast hn : (b : WithTop ℕ) ≤ ↑n) (hb n)

end Q473.CE74

#print axioms Q473.CE74.escaping2896
