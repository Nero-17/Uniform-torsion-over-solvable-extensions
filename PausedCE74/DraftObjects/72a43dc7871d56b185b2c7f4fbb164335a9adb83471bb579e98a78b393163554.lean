import ExplicitDepth57
namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem depth_closed66 (c h : ℕ) : bracketDepth50 c h = c * (2^h - 1) := by
  have he : bracketDepth50 c h + c = c * 2^h := by
    induction h with
    | zero => simp [bracketDepth50]
    | succ h ih =>
      rw [bracketDepth50, pow_succ, ← mul_assoc, ← ih]
      ring
  rw [Nat.mul_sub, mul_one, ← he, Nat.add_sub_cancel]

theorem depth_mono66 (c : ℕ) : Monotone (bracketDepth50 c) := by
  apply monotone_nat_of_le_succ
  intro h
  rw [bracketDepth50 c (h+1)]
  omega

theorem image_finite_depth66 {G : Type*} [Group G] {ι : Type} [Fintype ι]
    (τ : G →* Mˣ) (D : ℕ → Subgroup G)
    (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (r : ι → M) (L : Set M) (gen : L = ↑(Submodule.span ℤ_[p] (Set.range r)))
    (clear : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈ matrixBracketSpan52 L)
    (base : ∀ X ∈ L, normalizedFamily24 ((D 0).map τ) X)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0) :
    ∃ c : ℕ, ∀ H h : ℕ, h ≤ H → (∀ x : Fin d → ℤ_[p], (∀ a : D h, (τ a.val).val *ᵥ x = x) → x = 0) ∧
      ∀ a C E : ℕ, c * (2^(H+1) - 1) + 1 + max C E ≤ a →
        ∀ X ∈ Submodule.span ℤ_[p] (Set.range r),
        ∀ Y ∈ Submodule.span ℤ_[p] (Set.range r),
        (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          (p : ℤ_[p])^(3*a-C) • X = (p : ℤ_[p]) • z) ∧
        (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          (p : ℤ_[p])^(4*a-E) • Y = (p : ℤ_[p]) • z) := by
  obtain ⟨c,hc⟩ := image_explicit_depth57 τ D step r L gen clear base none
  refine ⟨c, ?_⟩
  intro H h hh
  refine ⟨(hc h).1, ?_⟩
  intro a C E ha
  apply (hc h).2 a C E
  rw [← depth_closed66 c (H+1)] at ha
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (depth_mono66 c (Nat.succ_le_succ hh)) 1) (max C E)) ha

end Q473Plus.Lie.Grid.Model
