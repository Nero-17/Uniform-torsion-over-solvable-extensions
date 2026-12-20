import Q473VolumeNormalLoss
open Filter
namespace Q473Plus.Cad

theorem normal_uniform_nonmembership {G P J : Type} [Group G] [Group P]
    [Fintype J] (N : ℕ → Subgroup G) (anti : Antitone N)
    (mon : G →* P) (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → G) (bound : J → ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ j in atTop, ∀ i, ∀ k : Fin (bound i + 1),
      mon (γ i) ^ (k : ℕ) ≠ 1 → γ i ^ (k : ℕ) ∉ N (φ j) := by
  have htail : ∀ᶠ n in atTop, ∀ i, ∀ k : Fin (bound i + 1),
      mon (γ i) ^ (k : ℕ) ≠ 1 → γ i ^ (k : ℕ) ∉ N n := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro k
    by_cases h : mon (γ i) ^ (k : ℕ) = 1
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have miss : ¬ ∀ n, γ i ^ (k : ℕ) ∈ N n := by
      intro all
      exact h ((map_pow mon (γ i) (k : ℕ)).symm.trans (kernel _ all))
    obtain ⟨n, hn⟩ := not_forall.mp miss
    filter_upwards [eventually_ge_atTop n] with m hm
    exact fun _ mem => hn (anti hm mem)
  exact hφ.eventually htail

#print axioms normal_uniform_nonmembership
end Q473Plus.Cad
