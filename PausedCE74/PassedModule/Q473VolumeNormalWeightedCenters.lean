import Q473VolumeNormalCenterRatio
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_normal_weighted_centers {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (atlas : ∀ n i, Vol473DiscAtlas (MulAction.toPermHom G (G ⧸ N n) (γ i))
      (e n i) (deg n i))
    (rays : Finset J) (weight : J → ℝ)
    (inf : ∀ i ∈ rays, ∀ k : ℕ, 0 < k → mon (γ i) ^ k ≠ 1)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun j => ∑ i ∈ rays, weight i *
      (((∑ c, deg (φ j) i c : ℕ) : ℝ) / (N (φ j)).index)) atTop (𝓝 0) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ i ∈ rays,
      ((∑ c, deg (φ j) i c : ℕ) : ℝ) / (N (φ j)).index < δ := by
  have h := fun i hi => volume_normal_center_ratio N anti mon kernel γ e deg atlas i (inf i hi) φ hφ
  constructor
  · simpa using tendsto_finsetSum rays (fun i hi =>
      (tendsto_const_nhds (x := weight i)).mul (h i hi))
  · intro δ hδ
    exact (Filter.eventually_all_finset rays).2 fun i hi =>
      (h i hi).eventually (Iio_mem_nhds hδ)
#print axioms volume_normal_weighted_centers
end Q473Plus.Cad
