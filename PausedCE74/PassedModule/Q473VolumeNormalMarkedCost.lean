import Q473VolumeNormalFixedZero
import Q473VolumeSupportCostTail
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
set_option maxHeartbeats 3000000
open Fin.CommRing in
theorem volume_normal_marked_cost
    {G P : Type} [Group G] [Group P]
    (N : ℕ → Subgroup G) [∀ l, (N l).Normal] [∀ l, Fintype (G ⧸ N l)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ l, g ∈ N l) → mon g = 1)
    (γ : G) (eps : ℝ) (pos : 0 < eps)
    {I : ℕ → Type} [∀ l, Fintype (I l)]
    (e d : ∀ l, I l → ℕ) [∀ l i, NeZero (e l i)]
    (E : ∀ l, (Σ i, Fin (e l i) × Fin (d l i)) ≃ (G ⧸ N l))
    (turn : ∀ l i j k, γ • E l ⟨i,j,k⟩ = E l ⟨i,j+1,k⟩)
    (marked : ∀ l, Finset (I l))
    (identify : ∀ l, marked l = discMarked (mon γ) eps (e l))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (n : ℕ) (q : ℕ → ℝ)
    {A : ℕ → ℕ → Type} [∀ l k, AddCommGroup (A l k)] [∀ l k, Module ℂ (A l k)]
    (V : ∀ l, ℕ → ↥(marked l) → ℕ → Type)
    [∀ l k i j, AddCommGroup (V l k i j)] [∀ l k i j, Module ℂ (V l k i j)]
    [∀ l k i j, FiniteDimensional ℂ (V l k i j)]
    (res : ∀ l k (i : ↥(marked l)), A l k →ₗ[ℂ] V l k i (e l i.val))
    (C D : ∀ l, ↥(marked l) → ℕ → ℝ) (empty : ∀ l k i, finrank ℂ (V l k i 0) = 0)
    (layer : ∀ l (i : ↥(marked l)), ∀ j < e l i.val, ∀ᶠ k in atTop,
      (finrank ℂ (V l k i (j+1)) : ℝ) - finrank ℂ (V l k i j) ≤
      (d l i.val : ℝ) * q k + ((d l i.val : ℝ) * C l i j + D l i j) * (m k : ℝ) ^ n)
    (W : ℕ → ℕ → ℕ → Type) [∀ l k j, AddCommGroup (W l k j)] [∀ l k j, Module ℂ (W l k j)]
    [∀ l k j, FiniteDimensional ℂ (W l k j)]
    (step : ∀ l, ∀ᶠ k in atTop, ∀ j < m k,
      ∃ restrict : W l k j →ₗ[ℂ] LinearMap.range (LinearMap.pi (res l k)),
        Nonempty ((LinearMap.ker restrict) ≃ₗ[ℂ] W l k (j+1)))
    {L : ℝ} (hq : Tendsto (fun k => q k / (m k : ℝ)^(n+1)) atTop (𝓝 L))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ k in atTop,
      ((finrank ℂ (W (φ l) k 0) - finrank ℂ (W (φ l) k (m k)) : ℕ) : ℝ) /
        (m k : ℝ)^(n+2) / Fintype.card (G ⧸ N (φ l)) < ε := by
  have mass := arbitrary_disc_mass (C := I) (fun l => MulAction.toPermHom G (G ⧸ N l) γ)
    (mon γ) (volume_normal_fixed_zero N anti mon kernel γ) pos e d E turn
  have ratio : Tendsto (fun l => ((∑ i ∈ marked l, e l i * d l i : ℕ) : ℝ) /
      Fintype.card (G ⧸ N l) * L) atTop (𝓝 0) := by
    have h : Tendsto (fun l => ((∑ i ∈ marked l, e l i * d l i : ℕ) : ℝ) /
        Fintype.card (G ⧸ N l)) atTop (𝓝 0) := by
      apply mass.congr'
      filter_upwards with l
      simp only [identify l]
    simpa using h.mul_const L
  suffices htail : ∀ᶠ l in atTop, ∀ᶠ k in atTop,
      ((finrank ℂ (W l k 0) - finrank ℂ (W l k (m k)) : ℕ) : ℝ) /
        (m k : ℝ)^(n+2) / Fintype.card (G ⧸ N l) < ε by
    exact hφ.eventually htail
  filter_upwards [ratio.eventually (gt_mem_nhds hε)] with l hl
  have hd : (0 : ℝ) < Fintype.card (G ⧸ N l) := by positivity
  have hb : ((∑ i ∈ marked l, e l i * d l i : ℕ) : ℝ) * L <
      ε * Fintype.card (G ⧸ N l) := by
    apply (div_lt_iff₀ hd).mp
    rw [mul_div_right_comm]
    exact hl
  filter_upwards [volumeSupportCostTail (marked l) (e l) (d l) m hm n q (V l) (res l)
    (C l) (D l) (empty l) (layer l) (W l) (step l) hq hb] with k hk
  exact (div_lt_iff₀ hd).mpr hk
#print axioms volume_normal_marked_cost
end Q473Plus.Cad

