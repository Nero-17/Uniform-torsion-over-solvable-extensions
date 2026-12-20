import Mathlib

namespace Q473Plus.CE74.D05

/-- The two recursive ranks are strictly smaller. A branch lists the
stable intermediate lattices for one pair of representatives. -/
theorem enumerate (M : Type*) (rank : M → ℕ) (iso : M → M → Prop)
    (base : ℕ → List M) (branch : M → M → List M)
    (split : ∀ x, (∃ y ∈ base (rank x), iso x y) ∨
      ∃ u v, rank u < rank x ∧ rank v < rank x ∧ rank u + rank v = rank x ∧
        ∀ a b, iso u a → iso v b → ∃ y ∈ branch a b, iso x y) :
    ∀ r : ℕ, ∃ L : List M, ∀ x, rank x = r → ∃ y ∈ L, iso x y := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    classical
    choose lists covers using fun i : Fin r => ih i.val i.isLt
    let pairs := (Finset.univ : Finset (Fin r × Fin r)).filter
      (fun p => p.1.val + p.2.val = r)
    refine ⟨base r ++ pairs.toList.flatMap (fun p =>
      (lists p.1).flatMap (fun a => (lists p.2).flatMap (branch a))), ?_⟩
    intro x hx
    rcases split x with ⟨y, hy, he⟩ | ⟨u, v, hu, hv, hsum, lift⟩
    · rw [hx] at hy
      exact ⟨y, List.mem_append.mpr (.inl hy), he⟩
    · rw [hx] at hu hv hsum
      let i : Fin r := ⟨rank u, hu⟩
      let j : Fin r := ⟨rank v, hv⟩
      obtain ⟨a, ha, hua⟩ := covers i u rfl
      obtain ⟨b, hb, hvb⟩ := covers j v rfl
      obtain ⟨y, hy, he⟩ := lift a b hua hvb
      have hp : (i, j) ∈ pairs.toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩)
      exact ⟨y, List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨(i, j), hp, List.mem_flatMap.mpr
          ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, hy⟩⟩⟩)), he⟩

/-- Apply the same enumeration to left modules over the opposite order. -/
theorem rightModules (R : Type*) [Ring R] (M : Type*) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (rank : Submodule Rᵐᵒᵖ M → ℕ)
    (base : ℕ → List (Submodule Rᵐᵒᵖ M))
    (branch : Submodule Rᵐᵒᵖ M → Submodule Rᵐᵒᵖ M → List (Submodule Rᵐᵒᵖ M))
    (split : ∀ x, (∃ y ∈ base (rank x), Nonempty (x ≃ₗ[Rᵐᵒᵖ] y)) ∨
      ∃ u v, rank u < rank x ∧ rank v < rank x ∧ rank u + rank v = rank x ∧
        ∀ a b : Submodule Rᵐᵒᵖ M, Nonempty (u ≃ₗ[Rᵐᵒᵖ] a) →
          Nonempty (v ≃ₗ[Rᵐᵒᵖ] b) → ∃ y ∈ branch a b, Nonempty (x ≃ₗ[Rᵐᵒᵖ] y)) :
    ∀ r : ℕ, ∃ L : List (Submodule Rᵐᵒᵖ M), ∀ x, rank x = r →
      ∃ y ∈ L, Nonempty (x ≃ₗ[Rᵐᵒᵖ] y) :=
  enumerate _ rank (fun x y => Nonempty (x ≃ₗ[Rᵐᵒᵖ] y)) base branch split

end Q473Plus.CE74.D05
