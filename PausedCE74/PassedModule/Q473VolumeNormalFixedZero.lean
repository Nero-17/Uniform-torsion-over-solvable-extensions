import Q473VolumeNormalUniform
import Q473VolumeDiscCenterMass
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

private theorem volume_fixed_mem_action {D : Type} [Fintype D]
    (σ : Equiv.Perm D) (k : ℕ) (x : D) (hx : x ∈ fixedSheets σ k) :
    (σ ^ k) x = x := (Finset.mem_filter.mp hx).2

theorem volume_normal_fixed_zero {G P : Type} [Group G] [Group P]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : G) (k : ℕ) (hk : mon γ ^ k ≠ 1) :
    Tendsto (fun n => ((fixedSheets (MulAction.toPermHom G (G ⧸ N n) γ) k).card : ℝ) /
      Fintype.card (G ⧸ N n)) atTop (𝓝 0) := by
  have miss : ¬ ∀ n, γ ^ k ∈ N n := by
    intro all
    exact hk ((map_pow mon γ k).symm.trans (kernel _ all))
  obtain ⟨n, hn⟩ := not_forall.mp miss
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  have empty : fixedSheets (MulAction.toPermHom G (G ⧸ N m) γ) k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have fixed : ((MulAction.toPermHom G (G ⧸ N m) γ) ^ k) x = x :=
      volume_fixed_mem_action _ _ _ hx
    rw [← map_pow] at fixed
    change (γ ^ k) • x = x at fixed
    have cancel : QuotientGroup.mk' (N m) (γ ^ k) * x = 1 * x := by
      rw [one_mul]
      clear hx
      induction x using QuotientGroup.induction_on with
      | _ y => exact fixed
    exact hn (anti hm ((QuotientGroup.eq_one_iff _).mp (mul_right_cancel cancel)))
  simp only [empty, Finset.card_empty, Nat.cast_zero, zero_div]
#print axioms volume_normal_fixed_zero
end Q473Plus.Cad

