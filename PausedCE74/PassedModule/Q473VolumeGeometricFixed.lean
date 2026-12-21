import Q473VolumeNormalFixedZero
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_fixedSheets_equiv {Q D : Type} [Fintype Q] [Fintype D]
    (H : Q ≃ D) (τ : Equiv.Perm Q) (σ : Equiv.Perm D)
    (step : ∀ x, H (τ x) = σ (H x)) (k : ℕ) :
    (fixedSheets τ k).card = (fixedSheets σ k).card := by
  have power : ∀ j : ℕ, ∀ x, H ((τ ^ j) x) = (σ ^ j) (H x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, step]
  have mem : ∀ x, x ∈ fixedSheets τ k ↔ H x ∈ fixedSheets σ k := by
    intro x
    simp only [fixedSheets, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← power k x, H.injective.eq_iff]
  refine Finset.card_bij (fun x _ => H x) ?_ ?_ ?_
  · exact fun x hx => (mem x).mp hx
  · exact fun _ _ _ _ he => H.injective he
  · intro y hy
    obtain ⟨x, rfl⟩ := H.surjective y
    exact ⟨x, (mem x).mpr hy, rfl⟩

theorem volume_normal_geometric_zero {G P : Type} [Group G] [Group P]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    {D : ℕ → Type} [∀ n, Fintype (D n)]
    (H : ∀ n, (G ⧸ N n) ≃ D n) (γ : G) (σ : ∀ n, Equiv.Perm (D n))
    (step : ∀ n x, H n (γ • x) = σ n (H n x))
    (k : ℕ) (hk : mon γ ^ k ≠ 1) :
    Tendsto (fun n => ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
  apply (volume_normal_fixed_zero N anti mon kernel γ k hk).congr'
  filter_upwards with n
  have eq := volume_fixedSheets_equiv (H n) (MulAction.toPermHom G (G ⧸ N n) γ)
    (σ n) (step n) k
  exact congrArg₂ (fun a b : ℕ => (a : ℝ) / (b : ℝ)) eq (Fintype.card_congr (H n))
#print axioms volume_normal_geometric_zero
end Q473Plus.Cad
