import L01

namespace Q473Plus.Lie.Grid.Model

variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem bracket_generators54 {ι : Type} (r : ι → M) (L S : Set M) (c e : ℕ)
    (hr : ∀ i, r i ∈ L)
    (base : ∀ X ∈ L, (p : ℤ_[p]) ^ c • X ∈ Submodule.span ℤ_[p]
      {Z | ∃ A ∈ L, ∃ B ∈ L, A * B - B * A = Z})
    (prev : ∀ X ∈ L, (p : ℤ_[p]) ^ e • X ∈ Submodule.span ℤ_[p] S) :
    ∀ i, ∃ n : ℕ, (p : ℤ_[p]) ^ n • r i ∈ matrixBracketSpan52 S := by
  intro i
  refine ⟨c + 2 * e, ?_⟩
  unfold matrixBracketSpan52
  exact bracket_step39 L S {z | ∃ x ∈ S, ∃ y ∈ S, z = x * y - y * x}
    c e base prev (fun x hx y hy => ⟨x, hx, y, hy, rfl⟩) (r i) (hr i)

theorem bracket_errors_from_previous54 {ι : Type} [Fintype ι] (r : ι → M)
    (L S : Set M) (c e : ℕ) (hr : ∀ i, r i ∈ L)
    (base : ∀ X ∈ L, (p : ℤ_[p]) ^ c • X ∈ Submodule.span ℤ_[p]
      {Z | ∃ A ∈ L, ∃ B ∈ L, A * B - B * A = Z})
    (prev : ∀ X ∈ L, (p : ℤ_[p]) ^ e • X ∈ Submodule.span ℤ_[p] S) :
    ∃ b : ℕ, ∀ (a C D : ℕ), b + 1 + max C D ≤ a →
      ∀ x ∈ Submodule.span ℤ_[p] (Set.range r),
      ∀ y ∈ Submodule.span ℤ_[p] (Set.range r),
      (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (3 * a - C) • x = (p : ℤ_[p]) • z) ∧
      (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (4 * a - D) • y = (p : ℤ_[p]) • z) :=
  scaled_bracket_errors52 r S (bracket_generators54 r L S c e hr base prev)

end Q473Plus.Lie.Grid.Model
