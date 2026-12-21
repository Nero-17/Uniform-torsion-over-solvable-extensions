import Q473VolumeNormalAtlasShort
open Filter Topology
namespace Q473Plus.Cad
theorem volume_normal_cofinal_branch {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G) 
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (atlas : ∀ n i, Vol473DiscAtlas (MulAction.toPermHom G (G ⧸ N n) (γ i))
      (e n i) (deg n i)) 
    (i : J) (inf : ∀ k : ℕ, 0 < k → mon (γ i) ^ k ≠ 1)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (branch : ∀ j, C (φ j) i) (active : ∀ j, 0 < deg (φ j) i (branch j)) :
    Tendsto (fun j => (N (φ j)).index) atTop atTop ∧
    Tendsto (fun j => e (φ j) i (branch j)) atTop atTop ∧
    Tendsto (fun j => (e (φ j) i (branch j) : ℝ)⁻¹) atTop (𝓝 0) := by
  have hidx := (volume_normal_index_growth N anti mon kernel (γ i) inf).comp hφ
  have grow : Tendsto (fun j => e (φ j) i (branch j)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    obtain ⟨M, hM⟩ := volume_normal_atlas_short N anti mon kernel γ (fun _ => B) e deg atlas
    filter_upwards [hφ.eventually (eventually_ge_atTop M)] with j hj
    by_contra! small
    have dvd := hM (φ j) hj i (branch j) (active j) small.le
    exact inf _ (NeZero.pos (e (φ j) i (branch j))) (orderOf_dvd_iff_pow_eq_one.mp dvd)
  have hreal : Tendsto (fun j => (e (φ j) i (branch j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  exact ⟨hidx, grow, tendsto_inv_atTop_zero.comp hreal⟩
#print axioms volume_normal_cofinal_branch
end Q473Plus.Cad
