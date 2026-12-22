import Q473Plus.Lie.RankGrowth

namespace Q473Plus.Lie.Grid.Model

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Values of actual balanced bracket expressions, before taking spans. -/
def towerWords (A : M →ₗ[R] M →ₗ[R] M) : ℕ → Set M
  | 0 => Set.univ
  | n+1 => {z | ∃ x ∈ towerWords A n, ∃ y ∈ towerWords A n, A x y = z}

theorem towerWords_span (A : M →ₗ[R] M →ₗ[R] M) (n : ℕ) :
    Submodule.span R (towerWords A n) = layer A ⊤ n := by
  induction n with
  | zero => exact Submodule.span_univ
  | succ n ih =>
    change Submodule.span R (towerWords A (n+1)) =
      Submodule.span R {z | ∃ x ∈ layer A ⊤ n, ∃ y ∈ layer A ⊤ n, A x y = z}
    rw [← ih]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,Submodule.subset_span hx,y,Submodule.subset_span hy,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      let S := Submodule.span R (towerWords A (n+1))
      have left : Submodule.span R (towerWords A n) ≤ S.comap (A.flip y) := by
        apply Submodule.span_le.mpr
        intro u hu
        have right : Submodule.span R (towerWords A n) ≤ S.comap (A u) := by
          apply Submodule.span_le.mpr
          intro v hv
          change A u v ∈ Submodule.span R (towerWords A (n+1))
          exact Submodule.subset_span ⟨u,hu,v,hv,rfl⟩
        exact right hy
      exact left hx
end

/-- A fixed depth-N detector supplies an actual word at every requested depth. -/
theorem towerWord_detector {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) {N : ℕ} (rank : Module.finrank ℤ_[p] M ≤ N)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    (t : ℕ) (det : ∃ y ∈ layer A ⊤ N, ¬ (p : ℤ_[p])^(t+1) ∣ φ y)
    (h : ℕ) :
    ∃ y ∈ towerWords A h, ¬ (p : ℤ_[p])^(rankBound theory N * 2^h * (t+1)+1) ∣ φ y := by
  let k := rankBound theory N * 2^h * (t+1)
  by_contra! bad
  have all : layer A ⊤ h ≤ Submodule.comap φ (Ideal.span {(p : ℤ_[p])^(k+1)}) := by
    rw [← towerWords_span]
    apply Submodule.span_le.mpr
    intro y hy
    exact Ideal.mem_span_singleton.mpr (bad y hy)
  have deep (y : M) (hy : y ∈ layer A ⊤ h) : (p : ℤ_[p])^(k+1) ∣ φ y :=
    Ideal.mem_span_singleton.mp (all hy)
  exact Nat.not_succ_le_self k (rank_growth theory rank A φ sk jac t h (k+1) det deep)

end Q473Plus.Lie.Grid.Model
