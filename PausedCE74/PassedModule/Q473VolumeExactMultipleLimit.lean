import Q473VolumeAllMultiplePeak
open Filter Topology Module
namespace Q473Plus.Cad

noncomputable def volumeMultiplePeak (r q : ℕ) (h : ℕ → ℕ) : ℝ :=
  sInf {t : ℝ | ∀ᶠ j : ℕ in atTop, q ∣ j →
    ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * h j ≤ t}

theorem volume_exact_multiple_limit (r q : ℕ) (hq : 0 < q)
    (G U : ℕ → Type) [∀ j, AddCommGroup (G j)] [∀ j, Module ℂ (G j)]
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] [∀ j, FiniteDimensional ℂ (U j)]
    (embed : ∀ᶠ k : ℕ in atTop, ∃ f : G (q*k) →ₗ[ℂ] U k, Function.Injective f)
    (p : Polynomial ℝ) (degree : p.natDegree ≤ r+1)
    (hilbert : ∀ᶠ k : ℕ in atTop, (finrank ℂ (U k) : ℝ) = p.eval ((q*k : ℕ) : ℝ))
    {c : ℝ} (hc : 0 < c) (big : ∀ N : ℕ, ∃ k ≥ N,
      c ≤ ((r+1).factorial : ℝ) / ((q*k : ℕ) : ℝ)^(r+1) * finrank ℂ (G (q*k))) :
    0 < volumeMultiplePeak r q (fun j => finrank ℂ (G j)) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k =>
        ((r+1).factorial : ℝ) / ((q * ψ k : ℕ) : ℝ)^(r+1) *
          finrank ℂ (G (q * ψ k))) atTop
        (𝓝 (volumeMultiplePeak r q (fun j => finrank ℂ (G j)))) := by
  let a := fun k : ℕ => ((r+1).factorial : ℝ) / ((q*k : ℕ) : ℝ)^(r+1) *
    finrank ℂ (G (q*k))
  let S := {t : ℝ | ∀ᶠ k in atTop, a k ≤ t}
  have ne : S.Nonempty := tower_hilbert_bound (r := r) (volume_multiple_cofinal q hq)
    (fun k => G (q*k)) U embed p degree hilbert
  have low : c ∈ lowerBounds S := by
    intro t ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (show ∀ᶠ k in atTop, a k ≤ t from ht)
    obtain ⟨k, hk, h⟩ := big N
    exact h.trans (hN k hk)
  have eq : volumeMultiplePeak r q (fun j => finrank ℂ (G j)) = sInf S :=
    volume_all_multiple_peak q hq (fun j => ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
      finrank ℂ (G j))
  rw [eq]
  refine ⟨hc.trans_le (le_csInf ne low), volume_realizing_subsequence a (sInf S) ?_ ?_⟩
  · intro t ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ne ht
    exact (show ∀ᶠ k in atTop, a k ≤ u from hu).mono fun _ h => h.trans hut.le
  · intro t ht N
    by_contra! bad
    have hs : t ∈ S := eventually_atTop.mpr ⟨N, bad⟩
    exact ht.not_ge (csInf_le (show BddBelow S from ⟨c, low⟩) hs)
#print axioms volume_exact_multiple_limit
end Q473Plus.Cad
