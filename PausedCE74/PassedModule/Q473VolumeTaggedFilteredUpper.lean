import Q473VolumeNonsurjectiveBranchUpper
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_tagged_filtered_upper {I C : Type} {R : I → Type}
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (S : ℕ → Submodule ℂ (∀ i, R i)) [∀ k, FiniteDimensional ℂ (S k)]
    (tag : I → Option C) (marked : Finset C)
    (e d : C → ℕ) (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (outside : ∀ k (a : S k) i, (¬∃ c : ↥marked, tag i = some c.val) → a.val i = 0)
    (err : ↥marked → ℕ → Polynomial ℝ)
    (V : ↥marked → ℕ → ℕ → Type)
    [∀ c k j, AddCommGroup (V c k j)] [∀ c k j, Module ℂ (V c k j)]
    [∀ c k j, FiniteDimensional ℂ (V c k j)]
    (zero : ∀ c, ∀ᶠ k in atTop, finrank ℂ (V c k 0) = 0)
    (endpoint : ∀ c : ↥marked, ∀ᶠ k in atTop,
      Nonempty (↥(LinearMap.range (volumeBranchRestriction (S k) tag c.val)) ≃ₗ[ℂ]
        V c k (e c.val)))
    (low : ∀ c : ↥marked, ∀ j < e c.val, (err c j).degree < (r : WithBot ℕ))
    (layer : ∀ c : ↥marked, ∀ j < e c.val, ∀ᶠ k in atTop,
      ∃ π : V c k (j+1) →ₗ[ℂ] V c k j, (finrank ℂ (LinearMap.ker π) : ℝ) ≤
        (d c.val : ℝ) * q.eval (m k : ℝ) + (err c j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (S k) : ℝ) ≤
        ((∑ c ∈ marked, e c * d c : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  refine volume_tagged_ray_upper S tag marked e d r q m outside err ?_
  intro c
  obtain ⟨hd, hu⟩ := volume_nonsurjective_branch_upper (e c.val) (d c.val) r q m
    (err c) (V c) (zero c) (low c) (layer c)
  refine ⟨hd, ?_⟩
  filter_upwards [hu, endpoint c] with k hk he
  obtain ⟨eq⟩ := he
  rw [eq.finrank_eq]
  exact hk
end Q473Plus.Cad
