import Q473VolumeKummerBallAtlas
namespace Q473Plus.Cad

theorem volume_kummer_rotated_atlas {C D : Type} (σ : Equiv.Perm D)
    (e deg : C → ℕ) [∀ x, NeZero (e x)] (b : ℂ) (hn : b ≠ 0)
    (chart : D ≃ {p : (Σ x, Fin (deg x)) × ℂ // p.2 ^ e p.1.1 = b})
    (rotate : ∀ a, (chart (σ a)).val = ((chart a).val.1,
      Complex.exp (2 * Real.pi * Complex.I / e (chart a).val.1.1) * (chart a).val.2)) :
    Vol473DiscAtlas σ e deg := by
  have hb : b ∈ Metric.ball (0 : ℂ) (‖b‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_add_one _
  refine volume_kummer_ball_atlas σ e deg _ b hb hn chart ?_
  intro a f hf start hp
  have he := NeZero.ne (e (chart a).val.1.1)
  have nz : (chart a).val.2 ≠ 0 := by
    intro h
    have hz := (chart a).property
    rw [h, zero_pow he] at hz
    exact hn hz.symm
  have nozero : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h
    have hz := hp t ht
    rw [h, zero_pow he] at hz
    exact mul_ne_zero (Complex.exp_ne_zero _) hn hz.symm
  have finish := pow_path_unique (Nat.pos_of_ne_zero he) hf
    (rootLift_continuous (e (chart a).val.1.1) (chart a).val.2).continuousOn
    nozero (fun t _ => rootLift_ne_zero _ nz t)
    (fun t ht => by rw [hp t ht, rootLift_pow he, (chart a).property])
    (start.trans (rootLift_zero _ _).symm)
  rw [rotate, finish, rootLift_one]
#print axioms volume_kummer_rotated_atlas
end Q473Plus.Cad
