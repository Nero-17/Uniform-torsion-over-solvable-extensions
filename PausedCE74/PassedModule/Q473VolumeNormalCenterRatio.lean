import Q473VolumeRegularCenterCount
import Q473VolumeNormalCofinalBranch
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_normal_center_ratio {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (atlas : ∀ n i, Vol473DiscAtlas (MulAction.toPermHom G (G ⧸ N n) (γ i))
      (e n i) (deg n i))
    (i : J) (inf : ∀ k : ℕ, 0 < k → mon (γ i) ^ k ≠ 1)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun j => ((∑ c, deg (φ j) i c : ℕ) : ℝ) /
      (N (φ j)).index) atTop (𝓝 0) := by
  have idx (n : ℕ) : 0 < (N n).index := by
    change 0 < Nat.card (G ⧸ N n)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have counts := fun n => volume_regular_center_count (N n) (γ i)
    (e n i) (deg n i) (atlas n i)
  have active (j : ℕ) : ∃ c, 0 < deg (φ j) i c := by
    by_contra! bad
    have z : ∑ c, deg (φ j) i c = 0 :=
      Finset.sum_eq_zero (fun c _ => Nat.eq_zero_of_le_zero (bad c))
    have h := (counts (φ j)).2.1
    rw [z, mul_zero] at h
    exact (idx (φ j)).ne' h
  choose branch positive using active
  have lim := (volume_normal_cofinal_branch N anti mon kernel γ e deg atlas i inf
    φ hφ branch positive).2.2
  apply lim.congr'
  filter_upwards with j
  have eq := (counts (φ j)).2.1
  rw [← (counts (φ j)).1 (branch j) (positive j)] at eq
  have hi : (0 : ℝ) < (N (φ j)).index := by exact_mod_cast idx (φ j)
  have he : (0 : ℝ) < e (φ j) i (branch j) := by exact_mod_cast NeZero.pos (e (φ j) i (branch j))
  rw [← one_div]
  apply (div_eq_div_iff he.ne' hi.ne').mpr
  rw [one_mul, mul_comm]
  exact_mod_cast eq

theorem volume_normal_marked_zero {G P J : Type} [Group G] [Group P] [Fintype J]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G) (ε : J → ℝ) (pos : ∀ i, 0 < ε i)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (atlas : ∀ n i, Vol473DiscAtlas (MulAction.toPermHom G (G ⧸ N n) (γ i))
      (e n i) (deg n i)) :
    ∀ᶠ n in atTop, ∀ i, (∑ c ∈ Finset.univ.filter (fun c =>
      if orderOf (mon (γ i)) ≠ 0 then e n i c < orderOf (mon (γ i))
      else ε i * (e n i c : ℝ) < 1), e n i c * deg n i c) = 0 := by
  choose b hb using fun i => exists_nat_gt (1 / ε i)
  obtain ⟨M, hM⟩ := volume_normal_atlas_short N anti mon kernel γ
    (fun i => max (orderOf (mon (γ i))) (b i)) e deg atlas
  filter_upwards [eventually_ge_atTop M] with n hn
  intro i
  apply Finset.sum_eq_zero
  intro c hc
  by_cases hd : deg n i c = 0
  · rw [hd, mul_zero]
  have marked := (Finset.mem_filter.mp hc).2
  have rule := hM n hn i c (Nat.pos_of_ne_zero hd)
  have he := NeZero.pos (e n i c)
  split at marked
  · exact (marked.not_ge (Nat.le_of_dvd he (rule (marked.le.trans (le_max_left _ _))))).elim
  · rename_i h
    have eq : orderOf (mon (γ i)) = 0 := not_not.mp h
    have lt : (e n i c : ℝ) < b i := ((lt_div_iff₀' (pos i)).mpr marked).trans (hb i)
    have small : e n i c < b i := by exact_mod_cast lt
    have dv := rule (small.le.trans (le_max_right _ _))
    rw [eq, zero_dvd_iff] at dv
    exact (he.ne' dv).elim
#print axioms volume_normal_center_ratio
#print axioms volume_normal_marked_zero
end Q473Plus.Cad
