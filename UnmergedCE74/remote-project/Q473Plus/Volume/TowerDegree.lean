import Q473Plus.Volume.StageGeometry

open Filter Topology Module

namespace Q473Plus.Volume

/-- A splitting of the geometric fibre computes the same degree as
the subgroup quotient used to identify the sheets at a fixed stage. -/
theorem geometric_tower_degree {G K : Type} [Group G] [Field K]
    (T : ℕ → Subgroup G) (b : ℕ)
    {S : ℕ → Type} [∀ n, Fintype (S n)]
    (identify : ∀ n, S n ≃ T b ⧸ (T (b+n)).comap (T b).subtype)
    {E : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Module K (E n)]
    (split : ∀ n, E n ≃ₗ[K] (S n → K)) (n : ℕ) :
    finrank K (E n) = Fintype.card (S n) ∧
      finrank K (E n) = ((T (b+n)).comap (T b).subtype).index := by
  have h : finrank K (E n) = Fintype.card (S n) := by
    classical
    rw [(split n).finrank_eq, Module.finrank_pi]
  refine ⟨h, ?_⟩
  rw [h, ← Nat.card_eq_fintype_card, Nat.card_congr (identify n)]
  rfl

/-- Apply twice, to the initial and final section counts in
`StageGeometry.ofFiber`, without changing the sequence of covers. -/
theorem stage_limit_of_split_fiber {K : Type} [Field K]
    {S E : Type} [Fintype S] [AddCommGroup E] [Module K E]
    (split : E ≃ₗ[K] (S → K)) (r : ℕ) (m sections : ℕ → ℕ) (v : ℝ)
    (h : Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (finrank K E * (m k : ℝ) ^ (r+1)) *
        sections k) atTop (𝓝 v)) :
    Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card S * (m k : ℝ) ^ (r+1)) *
        sections k) atTop (𝓝 v) := by
  classical
  rw [split.finrank_eq, Module.finrank_pi] at h
  exact h

end Q473Plus.Volume

