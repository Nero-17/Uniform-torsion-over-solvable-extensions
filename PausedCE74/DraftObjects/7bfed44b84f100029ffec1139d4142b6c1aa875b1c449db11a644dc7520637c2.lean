import Q473VolumeFactorialLoss
import TowerStageDegree

open Filter Topology
namespace Q473Plus.Cad

/-- CE74 2786–2793. Recover the original degree from the common-base sheets. -/
theorem volume_stage_factorial_loss {G J : Type} [Group G] [Fintype J]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    [∀ n, Fintype (G ⧸ T n)]
    [∀ n, Fintype (T b ⧸ (T n).comap (T b).subtype)]
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (mass : ∀ i, Tendsto (fun n => (rank n i : ℝ) /
      Fintype.card (T b ⧸ (T n).comap (T b).subtype)) atTop (𝓝 0)) :
    let p := fun n i => Polynomial.C (rank n i : ℝ) * boundary i + error n i
    (∀ n, b ≤ n → Fintype.card (G ⧸ T n) =
      Fintype.card (T b ⧸ (T n).comap (T b).subtype) * Fintype.card (G ⧸ T b)) ∧
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) /
      Fintype.card (G ⧸ T n)) atTop (𝓝 0) := by
  intro p
  have degree (n : ℕ) (hn : b ≤ n) : Fintype.card (G ⧸ T n) =
      Fintype.card (T b ⧸ (T n).comap (T b).subtype) * Fintype.card (G ⧸ T b) := by
    have h := stage_degree_card T anti b n hn
    change Nat.card (G ⧸ T n) = _ * Nat.card (G ⧸ T b) at h
    simpa only [Nat.card_eq_fintype_card] using h
  refine ⟨degree, ?_⟩
  have h := (volume_boundary_factorial_loss r boundary intersection lead rank error small
    (fun n => Fintype.card (T b ⧸ (T n).comap (T b).subtype)) mass).2
  have h' := h.div_const (Fintype.card (G ⧸ T b) : ℝ)
  rw [zero_div] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop b] with n hn
  simp only [p, degree n hn, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

end Q473Plus.Cad
