import Q473VolumeNormalUniform
import Q473VolumeDiscCenterMass
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

private theorem volume_uniform_mem_action {D : Type} [Fintype D]
    (σ : Equiv.Perm D) (k : ℕ) (x : D) (hx : x ∈ fixedSheets σ k) :
    (σ ^ k) x = x := (Finset.mem_filter.mp hx).2

theorem volume_normal_uniform_empty {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G) (bound : J → ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ i, ∀ k : Fin (bound i + 1),
      mon (γ i) ^ k.val ≠ 1 →
      fixedSheets (MulAction.toPermHom G (G ⧸ N n) (γ i)) k.val = ∅ := by
  apply eventually_atTop.1
  filter_upwards [normal_uniform_nonmembership N anti mon kernel γ bound id tendsto_id]
    with n hn
  intro i k hk
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have fixed : ((MulAction.toPermHom G (G ⧸ N n) (γ i)) ^ k.val) x = x :=
    volume_uniform_mem_action _ _ _ hx
  rw [← map_pow] at fixed
  change (γ i ^ k.val) • x = x at fixed
  have cancel : QuotientGroup.mk' (N n) (γ i ^ k.val) * x = 1 * x := by
    rw [one_mul]
    clear hx
    induction x using QuotientGroup.induction_on with
    | _ y => exact fixed
  exact hn i k hk ((QuotientGroup.eq_one_iff _).mp (mul_right_cancel cancel))

theorem volume_normal_uniform_ratio {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G) (bound : J → ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ j in atTop, ∀ i, ∀ k : Fin (bound i + 1), mon (γ i) ^ k.val ≠ 1 →
      ((fixedSheets (MulAction.toPermHom G (G ⧸ N (φ j)) (γ i)) k.val).card : ℝ) /
        (N (φ j)).index = 0 := by
  obtain ⟨M, hM⟩ := volume_normal_uniform_empty N anti mon kernel γ bound
  filter_upwards [hφ.eventually (eventually_ge_atTop M)] with j hj
  intro i k hk
  rw [hM (φ j) hj i k hk, Finset.card_empty, Nat.cast_zero, zero_div]
#print axioms volume_normal_uniform_empty
#print axioms volume_normal_uniform_ratio
end Q473Plus.Cad
