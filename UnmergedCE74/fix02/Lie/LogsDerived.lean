import LogsBracket
import Q473Plus.Lie.DerivedSpan
import Q473.Limit.Rational

namespace Q473Plus.Lie.Grid.Model
open NormedSpace Filter Topology

/-- A compatible lift at each precision suffices. The lifts need not form a sequence
of compatible group elements, since the target group layer is closed. -/
theorem derived_exp_of_corrections {p d : ℕ} [Fact p.Prime] {T : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat d p →+* T) (cont : Continuous ι)
    (U : Subgroup (Mat d p)ˣ) [CompactSpace U]
    (b : Mat d p →ₗ[ℤ_[p]] Mat d p →ₗ[ℤ_[p]] Mat d p)
    (n : ℕ)
    (corr : ∀ x ∈ layer b (actualLogLattice ι U) n, ∀ k : ℕ,
      ∃ g ∈ Subgroup.derivedSeries U n, ∃ z : Mat d p,
        ι g.val.val - exp (ι x) = ι ((p : ℤ_[p])^k • z)) :
    ∀ x ∈ layer b (actualLogLattice ι U) n,
      ∃ g ∈ (Subgroup.derivedSeries U n).topologicalClosure,
        ι g.val.val = exp (ι x) := by
  intro x hx
  choose g hg z hz using corr x hx
  letI : CompactSpace (Mat d p) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  have tp : Tendsto (fun k : ℕ => (p : ℚ_[p])^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have lim : Tendsto (fun k => ι (g k).val.val - exp (ι x)) atTop (𝓝 0) := by
    intro W hW
    have ev := Q473.Limit.eventually_pow_smul_subset_of_isCompact (isCompact_range cont) tp W hW
    change ∀ᶠ k in atTop, ι (g k).val.val - exp (ι x) ∈ W
    filter_upwards [ev] with k hk
    rw [hz]
    apply hk
    refine ⟨ι (z k), ⟨z k,rfl⟩, ?_⟩
    dsimp only
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, map_nsmul]
  have lim' : Tendsto (fun k => ι (g k).val.val) atTop (𝓝 (exp (ι x))) := by
    simpa using lim.add_const (exp (ι x))
  have c : Continuous (fun u : U => ι u.val.val) :=
    cont.comp (Units.continuous_val.comp continuous_subtype_val)
  have hc : IsCompact (closure (Subgroup.derivedSeries U n : Set U)) :=
    isClosed_closure.isCompact
  obtain ⟨u, hu, he⟩ := (hc.image c).isClosed.mem_of_tendsto lim'
    (Eventually.of_forall fun k => ⟨g k, subset_closure (hg k), rfl⟩)
  exact ⟨u, hu, he⟩

theorem actual_scaled_generator_exp {p d : ℕ} [Fact p.Prime] {T : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat d p)ˣ)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a) :
    ∀ g : U, ∃ y : Mat d p, y ∈ actualLogLattice ι U ∧
      ∀ k : ℕ, exp (ι ((p : ℤ_[p])^k • y)) =
        ι (g^(p^(k+(2*d^2+12)))).val.val := by
  obtain ⟨X, _, deep, ex⟩ := grid_log_exists ι cont inj small U level
  intro g
  refine ⟨(p : ℤ_[p])^(2*d^2+12) • X g, ?_, ?_⟩
  · obtain ⟨a,ha⟩ := deep g
    apply Submodule.subset_span
    exact ⟨g.val,g.property,a,by rw [ha],by rw [← ha]; exact ex g⟩
  · intro k
    rw [smul_smul, ← pow_add, ← logGrid_power U X ι inj small deep ex g, ex]

end Q473Plus.Lie.Grid.Model
