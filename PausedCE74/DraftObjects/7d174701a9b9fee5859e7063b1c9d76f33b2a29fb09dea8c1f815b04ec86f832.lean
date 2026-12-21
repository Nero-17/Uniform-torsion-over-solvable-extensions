import Q473VolumeNormalUniformEmpty
import Q473VolumeAtlasDiscOrbits
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
private theorem volume_return_mem {D : Type} [Fintype D] (σ : Equiv.Perm D)
    (k : ℕ) (s : D) (h : (σ ^ k) s = s) : s ∈ fixedSheets σ k :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem volume_normal_atlas_short {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G) (bound : J → ℕ)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (atlas : ∀ n i, Vol473DiscAtlas (MulAction.toPermHom G (G ⧸ N n) (γ i))
      (e n i) (deg n i)) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ i c, 0 < deg n i c → e n i c ≤ bound i →
      orderOf (mon (γ i)) ∣ e n i c := by
  obtain ⟨M, hM⟩ := volume_normal_uniform_empty N anti mon kernel γ bound
  refine ⟨M, ?_⟩
  intro n hn i c hd he
  obtain ⟨_, _, start, _, period⟩ :=
    volume_atlas_disc_orbits _ (e n i) (deg n i) (atlas n i)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  by_contra h
  have empty := hM n hn i ⟨e n i c, Nat.lt_succ_of_le he⟩ h
  have mem := volume_return_mem _ _ (start c ⟨0,hd⟩) (period c ⟨0,hd⟩)
  exact (Finset.eq_empty_iff_forall_notMem.mp empty) _ mem

theorem volume_normal_index_growth {G P : Type} [Group G] [Group P]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : G) (infinite : ∀ k : ℕ, 0 < k → mon γ ^ k ≠ 1) :
    Tendsto (fun n => (N n).index) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have h := normal_uniform_nonmembership N anti mon kernel
    (fun _ : Unit => γ) (fun _ => B) id tendsto_id
  filter_upwards [h] with n hn
  change B ≤ Nat.card (G ⧸ N n)
  rw [Nat.card_eq_fintype_card]
  by_contra! hs
  have hp : 0 < Fintype.card (G ⧸ N n) := Fintype.card_pos
  apply hn () ⟨Fintype.card (G ⧸ N n), Nat.lt_succ_of_le hs.le⟩ (infinite _ hp)
  have he : QuotientGroup.mk' (N n) (γ ^ Fintype.card (G ⧸ N n)) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one _
  exact (QuotientGroup.eq_one_iff _).mp he
#print axioms volume_normal_atlas_short
#print axioms volume_normal_index_growth
end Q473Plus.Cad
