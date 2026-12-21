import ImageDepth53
namespace Q473Plus.Lie.Grid.Model
open Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem errors_at_depth57 {ι : Type} [Fintype ι] (r : ι → M)
    (S : Set M) (b : ℕ)
    (hb : ∀ X ∈ Submodule.span ℤ_[p] (Set.range r),
      (p : ℤ_[p])^b • X ∈ matrixBracketSpan52 S) :
    ∀ (a C D : ℕ), b + 1 + max C D ≤ a →
      ∀ x ∈ Submodule.span ℤ_[p] (Set.range r),
      ∀ y ∈ Submodule.span ℤ_[p] (Set.range r),
      (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (3 * a - C) • x = (p : ℤ_[p]) • z) ∧
      (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p]) ^ a • w) '' S),
        (p : ℤ_[p]) ^ (4 * a - D) • y = (p : ℤ_[p]) • z) := by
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

theorem image_explicit_depth57 {G : Type*} [Group G] {ι : Type} [Fintype ι]
    (τ : G →* Mˣ) (D : ℕ → Subgroup G)
    (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (r : ι → M) (L : Set M) (gen : L = ↑(Submodule.span ℤ_[p] (Set.range r)))
    (clear : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈ matrixBracketSpan52 L)
    (base : ∀ X ∈ L, normalizedFamily24 ((D 0).map τ) X)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0) :
    ∃ c : ℕ, ∀ h : ℕ, (∀ x : Fin d → ℤ_[p], (∀ a : D h, (τ a.val).val *ᵥ x = x) → x = 0) ∧
      ∀ a C E : ℕ, bracketDepth50 c (h+1) + 1 + max C E ≤ a →
        ∀ X ∈ Submodule.span ℤ_[p] (Set.range r),
        ∀ Y ∈ Submodule.span ℤ_[p] (Set.range r),
        (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          (p : ℤ_[p])^(3*a-C) • X = (p : ℤ_[p]) • z) ∧
        (∃ z ∈ matrixBracketSpan52 ((fun w : M => (p : ℤ_[p])^a • w) '' bracketWords24 L h),
          (p : ℤ_[p])^(4*a-E) • Y = (p : ℤ_[p]) • z) := by
  obtain ⟨c,hc⟩ := bracket_clear39 r _ clear
  have first : ∀ X ∈ L, (p : ℤ_[p])^c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1) := by
    intro X hx
    rw [gen] at hx
    rw [← words_span53 L 0]
    exact hc X hx
  have depth := bracket_depth50 L c first
  refine ⟨c, ?_⟩
  intro h
  constructor
  · intro x fixed
    apply derived_span_zero24 ((D h).map τ) (bracketWords24 L h) L
      (image_family50 τ D step L base h)
      (fun X hx => ⟨bracketDepth50 c h, depth h X hx⟩) none x
    rintro u ⟨a,ha,rfl⟩
    exact fixed ⟨a,ha⟩
  · apply errors_at_depth57 r (bracketWords24 L h) (bracketDepth50 c (h+1))
    intro X hx
    rw [words_span53]
    apply depth (h+1)
    rw [gen]
    exact hx

end Q473Plus.Lie.Grid.Model
