import TowerSubsequence
import TowerCoordinates

open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem bounded_count_volume (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (bound : ∃ C : ℝ, ∀ᶠ k in atTop, a k ≤ C) :
    ∃ v : ℝ, (∀ t : ℝ, v < t → ∀ᶠ k in atTop, a k ≤ t) ∧
      ∀ t : ℝ, t < v → ∀ N : ℕ, ∃ k ≥ N, t < a k := by
  let S := {t : ℝ | ∀ᶠ k in atTop, a k ≤ t}
  have nonempty : S.Nonempty := bound
  have below : BddBelow S := by
    refine ⟨0, ?_⟩
    intro t ht
    obtain ⟨k, hk⟩ := (show ∀ᶠ k in atTop, a k ≤ t from ht).exists
    exact (ha k).trans hk
  refine ⟨sInf S, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt nonempty ht
    exact (show ∀ᶠ k in atTop, a k ≤ u from hu).mono (fun _ hk => hk.trans hut.le)
  · intro t ht N
    by_contra! h
    have member : t ∈ S := eventually_atTop.2 ⟨N, h⟩
    exact ht.not_ge (csInf_le below member)

theorem regular_volume_from_bound {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W]
    {B : ℕ → Type} [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    [∀ k, FiniteDimensional ℂ (B k)] (res : ∀ k, (X k).regular →ₗ[ℂ] B k)
    (localData : ∀ k, RestrictionCharts ℂ W (res k))
    (C : ℝ) (cost : ∀ᶠ k in atTop, (finrank ℂ (B k) : ℝ) ≤ C * (m k : ℝ)^r)
    (bound : ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ M) :
    ∃ v : ℝ, (∀ t : ℝ, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ t) ∧
      RegularSectionCharts r m X W v := by
  obtain ⟨v, upper, lower⟩ := bounded_count_volume
    (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular)
    (fun _ => by positivity) bound
  exact ⟨v, upper, regular_charts_of_limsup (X := X) res localData C cost upper lower⟩

end Q473Plus.Cad
