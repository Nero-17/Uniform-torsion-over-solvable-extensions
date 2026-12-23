import s02_383_ambient_loss
import s02_383_matrix_limit
import Q473Plus.Exact.Bracket

namespace Q473Plus.Exact.AtomFiltration383
open Filter Topology NormedSpace Module Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {W : Type} [NormedRing W]
  [NormedAlgebra ℚ_[p] W] [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
  [IsUltrametricDist W] [CompleteSpace W]

private theorem bracket_small383
    (B : W →ₗ[ℤ_[p]] W →ₗ[ℤ_[p]] W) (br : ∀ x y, B x y = x*y-y*x)
    (M : ℕ → Submodule ℤ_[p] W)
    (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ h in atTop, (M h : Set W) ⊆ U) :
    ∀ U ∈ 𝓝 (0 : W), ∀ᶠ h in atTop, (bracketSpan B (M h) : Set W) ⊆ U := by
  intro U hU
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  have ct : Continuous (fun z : W × W => z.1*z.2-z.2*z.1) :=
    (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)
  have ht := ct.tendsto ((0 : W), (0 : W))
  simp only [zero_mul, sub_self, nhds_prod_eq] at ht
  obtain ⟨V,hV,T,hT,hsub⟩ := Filter.mem_prod_iff.mp (ht (Metric.ball_mem_nhds _ hr))
  filter_upwards [small V hV, small T hT] with h hv ht'
  intro z hz
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  change z ∈ Submodule.span ℤ_[p] {w | ∃ x ∈ M h, ∃ y ∈ M h, B x y = w} at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [br]
    have he : x*y-y*x ∈ Metric.ball (0 : W) r :=
      hsub (show (x,y) ∈ V ×ˢ T from ⟨hv hx,ht' hy⟩)
    simpa only [Metric.mem_ball, dist_zero_right] using he
  | zero => simpa using hr
  | add a b _ _ ha hb =>
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)
  | smul c a _ ha =>
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] c a, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.property) ha

variable {A R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
  [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
  [Fintype R] [FiniteDimensional ℚ_[p] W] {S : Submodule ℚ_[p] W}
  (E : A ≃ₗ[ℚ_[p]] S) (b : Basis R ℚ_[p] S)

theorem lattice_errors
    (rep : ∀ x y : A, (E x : W) * (E y : W) - (E y : W) * (E x : W) =
      (E ⁅x,y⁆ : W))
    (hr : 0 < (expSeries ℚ_[p] W).radius)
    (B : W →ₗ[ℤ_[p]] W →ₗ[ℤ_[p]] W) (br : ∀ x y, B x y = x*y-y*x)
    (ref : FreeLieReferences p)
    (M : ℕ → Submodule ℤ_[p] W) (d : ℕ → SimpleIndex ℚ_[p] A → ℤ)
    (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ h in atTop, (M h : Set W) ⊆ U)
    (grow : ∀ i, Tendsto (fun h => d h i) atTop atTop)
    (deep : ∀ h i, ∀ x ∈ M h, x ∈ F E b i (d h i)) :
    ∃ c : ℕ, ∀ᶠ h in atTop, ∀ i : SimpleIndex ℚ_[p] A,
      (∀ x ∈ M h, ∀ y ∈ M h,
        matrixLog hr (exp x * exp y * exp (-x) * exp (-y)) - (x*y-y*x) ∈
          F E b i (3*d h i-9-2*(c : ℤ))) ∧
      (∀ x ∈ bracketSpan B (M h), ∀ y ∈ bracketSpan B (M h),
        matrixLog hr (exp x * exp y) - (x+y) ∈
          F E b i (4*d h i-6-3*(c : ℤ))) := by
  obtain ⟨c,hc⟩ := ambient_loss E b rep
  refine ⟨c, eventually_all.mpr ?_⟩
  intro i
  have loss (r s : ℤ) (u : W) (hu : u ∈ F E b i r) (v : W) (hv : v ∈ F E b i s) :
      B u v ∈ F E b i (r+s-(c : ℤ)) := by
    rw [br]
    exact hc i r s u v hu hv
  obtain ⟨U,hU,lim⟩ := Q473.MatrixLimit383.matrix_limit hr B br ref (F E b i)
    (antitone E b i) (closed E b i) c loss
    (fun a ha r z hz => (smul_mem_iff E b i a ha r z).mpr hz)
  filter_upwards [small U hU, bracket_small383 B br M small U hU,
    (grow i).eventually (eventually_ge_atTop ((c : ℤ)+4))] with h hm hb hd
  have depth (z : W) (hz : z ∈ bracketSpan B (M h)) :
      z ∈ F E b i (2*d h i-(c : ℤ)) := by
    unfold bracketSpan at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hz
      rw [two_mul]
      exact loss _ _ x (deep h i x hx) y (deep h i y hy)
    | zero => exact (F E b i _).zero_mem
    | add a b' _ _ ha hb' => exact (F E b i _).add_mem ha hb'
    | smul a x _ hx =>
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] a x]
      change (a : ℚ_[p]) • x ∈ _
      by_cases ha : (a : ℚ_[p]) = 0
      · rw [ha, zero_smul]
        exact (F E b i _).zero_mem
      have hv : 0 ≤ (a : ℚ_[p]).valuation := by
        have he : ‖(a : ℚ_[p])‖ ≤ 1 := a.property
        rw [Padic.norm_eq_zpow_neg_valuation ha, ← zpow_zero (p : ℝ),
          zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
            (1 : ℝ) < p)] at he
        omega
      exact antitone E b i (le_add_of_nonneg_right hv)
        ((smul_mem_iff E b i _ ha _ x).mpr hx)
  constructor
  · intro x hx y hy
    exact (lim _ hd x (hm hx) y (hm hy)).1 (deep h i x hx) (deep h i y hy)
  · intro x hx y hy
    exact (lim _ hd x (hb hx) y (hb hy)).2 (depth x hx) (depth y hy)

end Q473Plus.Exact.AtomFiltration383
