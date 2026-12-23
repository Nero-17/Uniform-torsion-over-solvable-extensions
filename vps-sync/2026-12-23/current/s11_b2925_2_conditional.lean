import Mathlib

namespace Q473.CE74.Strata2925
open Set

theorem fixed_component {G X C : Type*} [Group G] [MulAction G X] [MulAction G C]
    (component : X → C) (equivariant : ∀ (g : G) (x : X), component (g • x) = g • component x)
    (x : X) (rational : ∀ g : G, g • x = x)
    (transitive : ∀ c : C, ∃ g : G, g • component x = c) :
    ∀ c, c = component x := by
  intro c
  obtain ⟨g, rfl⟩ := transitive c
  rw [← equivariant, rational]

theorem s11_b2925_2_conditional {S X C : Type*} (dim : S → ℕ)
    (points good : S → Set X) (children : S → Finset S)
    (smaller : ∀ s t, t ∈ children s → dim t < dim s)
    (cover : ∀ s x, x ∈ points s → x ∈ good s ∨ ∃ t ∈ children s, x ∈ points t)
    (localImage : S → Type*) (classes : X → C)
    (embed : ∀ s, localImage s → C) (index : ∀ s, localImage s → ℕ)
    (bound : S → ℕ)
    (finiteIndex : ∀ s, {h : localImage s | index s h ≤ bound s}.Finite)
    (specialization : ∀ s x, x ∈ good s →
      ∃ h : localImage s, index s h ≤ bound s ∧ embed s h = classes x) :
    ∀ s, (classes '' points s).Finite := by
  suffices aux : ∀ n : ℕ, ∀ s, dim s = n → (classes '' points s).Finite by
    exact fun s => aux (dim s) s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs
    have lower : (⋃ t ∈ children s, classes '' points t).Finite := by
      apply (children s).finite_toSet.biUnion
      intro t ht
      exact ih (dim t) (by rw [← hs]; exact smaller s t ht) t rfl
    apply (((finiteIndex s).image (embed s)).union lower).subset
    rintro _ ⟨x, hx, rfl⟩
    rcases cover s x hx with hg | ⟨t, ht, hxt⟩
    · obtain ⟨h, hi, he⟩ := specialization s x hg
      exact Or.inl ⟨h, hi, he⟩
    · exact Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, ⟨x, hxt, rfl⟩⟩⟩)

end Q473.CE74.Strata2925
