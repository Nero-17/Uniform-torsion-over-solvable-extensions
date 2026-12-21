import Vol473DiscAtlas
namespace Q473Plus.Cad

theorem volume_kummer_ball_lift {e : ℕ} (he : e ≠ 0) {b z : ℂ} {r : ℝ}
    (hb : b ∈ Metric.ball (0 : ℂ) r) (hz : z ^ e = b) (t : ℝ) :
    rootLift e z t ^ e ∈ Metric.ball (0 : ℂ) r := by
  have hu : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [rootLift_pow he, hz, Metric.mem_ball, dist_zero_right, norm_mul, hu, one_mul]
  simpa only [Metric.mem_ball, dist_zero_right] using hb

theorem volume_kummer_ball_atlas {C D : Type} (σ : Equiv.Perm D)
    (e deg : C → ℕ) [∀ x, NeZero (e x)] (r : ℝ) (b : ℂ)
    (hb : b ∈ Metric.ball (0 : ℂ) r) (hn : b ≠ 0)
    (chart : D ≃ {p : (Σ x, Fin (deg x)) × ℂ // p.2 ^ e p.1.1 = b})
    (endpoint : ∀ a : D, ∀ f : ℝ → ℂ, ContinuousOn f (Set.Icc 0 1) →
      f 0 = (chart a).val.2 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ^ e (chart a).val.1.1 =
        Complex.exp (2 * Real.pi * Complex.I * t) * b) →
      (chart (σ a)).val = ((chart a).val.1, f 1)) :
    Vol473DiscAtlas σ e deg := by
  classical
  letI : TopologicalSpace C := ⊥
  letI : DiscreteTopology C := ⟨rfl⟩
  let Y := {p : (Σ x, Fin (deg x)) × ℂ // p.2 ^ e p.1.1 ∈ Metric.ball (0 : ℂ) r}
  let π : Y → ℂ := fun y => y.val.2 ^ e y.val.1.1
  let s : D ≃ {y : Y // π y = b} := chart.trans {
    toFun := fun p => ⟨⟨p.val, by rw [p.property]; exact hb⟩, p.property⟩
    invFun := fun y => ⟨y.val.val, y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine ⟨Y, inferInstance, Metric.ball (0 : ℂ) r, b, π, Equiv.refl _, s,
    hb, hn, continuous_subtype_val, fun _ => rfl, ?_⟩
  intro a
  have he := NeZero.ne (e (chart a).val.1.1)
  let f := rootLift (e (chart a).val.1.1) (chart a).val.2
  have hp (t : ℝ) : f t ^ e (chart a).val.1.1 =
      Complex.exp (2 * Real.pi * Complex.I * t) * b := by
    unfold f
    rw [rootLift_pow he, (chart a).property]
  let g : ℝ → Y := fun t => ⟨((chart a).val.1, f t),
    volume_kummer_ball_lift he hb (chart a).property t⟩
  have hf : Continuous f := rootLift_continuous _ _
  have hg : Continuous g := by
    exact (continuous_const.prodMk hf).subtype_mk _
  refine ⟨g, hg.continuousOn, ?_, ?_, fun t _ => hp t⟩
  · apply Subtype.ext
    change ((chart a).val.1, rootLift (e (chart a).val.1.1) (chart a).val.2 0) = (chart a).val
    rw [rootLift_zero]
  · apply Subtype.ext
    exact (endpoint a f hf.continuousOn (rootLift_zero _ _) (fun t _ => hp t)).symm
#print axioms volume_kummer_ball_lift
#print axioms volume_kummer_ball_atlas
end Q473Plus.Cad
