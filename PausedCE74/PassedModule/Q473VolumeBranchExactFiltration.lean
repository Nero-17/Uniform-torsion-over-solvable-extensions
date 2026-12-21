import Q473VolumeBranchHilbertFiltration
open Filter Module
namespace Q473Plus.Cad

theorem volume_branch_exact_filtration
    (e deg : ℕ) (m : ℕ → ℕ) (boundary : Polynomial ℝ) (err : ℕ → Polynomial ℝ)
    (V L : ℕ → ℕ → Type) (F : ℕ → Type)
    [∀ k j, AddCommGroup (V k j)] [∀ k j, Module ℂ (V k j)]
    [∀ k j, FiniteDimensional ℂ (V k j)]
    [∀ k j, AddCommGroup (L k j)] [∀ k j, Module ℂ (L k j)]
    [∀ k j, FiniteDimensional ℂ (L k j)]
    [∀ k, AddCommGroup (F k)] [∀ k, Module ℂ (F k)]
    (zero : ∀ᶠ k in atTop, finrank ℂ (V k 0) = 0)
    (endpoint : ∀ᶠ k in atTop, Nonempty (V k e ≃ₗ[ℂ] F k))
    (seq : ∀ j < e, ∀ᶠ k in atTop,
      ∃ π : V k (j+1) →ₗ[ℂ] V k j, Function.Surjective π ∧
        Nonempty (LinearMap.ker π ≃ₗ[ℂ] L k j))
    (layer : ∀ j < e, ∀ᶠ k in atTop, (finrank ℂ (L k j) : ℝ) =
      (deg : ℝ) * boundary.eval (m k : ℝ) + (err j).eval (m k : ℝ)) :
    ∀ᶠ k in atTop, ∃ v : ℕ → ℕ, v 0 = 0 ∧ v e = finrank ℂ (F k) ∧
      ∀ j < e, (v (j+1) : ℝ) = v j + ((deg : ℝ) * boundary.eval (m k : ℝ) +
        (err j).eval (m k : ℝ)) := by
  have all : ∀ᶠ k in atTop, ∀ j : Fin e,
      (finrank ℂ (V k (j.val+1)) : ℝ) = finrank ℂ (V k j.val) +
        ((deg : ℝ) * boundary.eval (m k : ℝ) + (err j.val).eval (m k : ℝ)) := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [seq j.val j.isLt, layer j.val j.isLt] with k hk hl
    obtain ⟨π, onto, ⟨eq⟩⟩ := hk
    exact volume_branch_exact_increment π onto eq _ hl
  filter_upwards [zero, endpoint, all] with k hz he ha
  obtain ⟨eq⟩ := he
  exact ⟨fun j => finrank ℂ (V k j), hz, eq.finrank_eq, fun j hj => ha ⟨j,hj⟩⟩

end Q473Plus.Cad
