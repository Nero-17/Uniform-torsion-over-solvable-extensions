import K01
import BracketClear39

namespace Q473Plus.Lie.Grid.Model

variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

noncomputable def matrixBracketSpan52 (S : Set M) : Submodule ℤ_[p] M :=
  Submodule.span ℤ_[p] {z | ∃ x ∈ S, ∃ y ∈ S, z = x * y - y * x}

theorem scaled_bracket_errors52 {ι : Type} [Fintype ι] (r : ι → M)
    (S : Set M)
    (h : ∀ i, ∃ n : ℕ, (p : ℤ_[p]) ^ n • r i ∈ matrixBracketSpan52 S) :
    ∃ b : ℕ, ∀ (a C D : ℕ), b + 1 + max C D ≤ a →
      ∀ x ∈ Submodule.span ℤ_[p] (Set.range r),
      ∀ y ∈ Submodule.span ℤ_[p] (Set.range r),
      (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (3 * a - C) • x = (p : ℤ_[p]) • z) ∧
      (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (4 * a - D) • y = (p : ℤ_[p]) • z) := by
  obtain ⟨b, hb⟩ := bracket_clear39 r (matrixBracketSpan52 S) h
  refine ⟨b, ?_⟩
  intro a C D ha x hx y hy
  let B := matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S)
  have scale : ∀ z ∈ matrixBracketSpan52 S, (p : ℤ_[p]) ^ (2 * a) • z ∈ B := by
    intro z hz
    unfold matrixBracketSpan52 at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hz
      apply Submodule.subset_span
      refine ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, ?_⟩
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
        two_mul, smul_sub]
    | zero => rw [smul_zero]; exact B.zero_mem
    | add u v _ _ hu hv => rw [smul_add]; exact B.add_mem hu hv
    | smul c u _ hu => rw [smul_comm]; exact B.smul_mem c hu
  have hB : ∀ z ∈ Submodule.span ℤ_[p] (Set.range r),
      (p : ℤ_[p]) ^ (2 * a + b) • z ∈ B := by
    intro z hz
    rw [pow_add, mul_smul]
    exact scale _ (hb z hz)
  exact Audit.K01.both_errors_mod_bracket (p : ℤ_[p]) _ B a b C D ha hB
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

end Q473Plus.Lie.Grid.Model
