import Mathlib

open Filter Topology

namespace Q473.CE74.B2896PairB

theorem infinite_index_limit {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X]
    (idx : X → WithTop ℕ) (u : ℕ → X)
    (isolated : ∀ x, idx x ≠ ⊤ → IsOpen ({x} : Set X))
    (growth : ∀ m : WithTop ℕ, m ≠ ⊤ → ∀ᶠ n in atTop, m < idx (u n)) :
    ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 x) ∧ idx x = ⊤ := by
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq u
  refine ⟨x, φ, hφ, hx, ?_⟩
  by_contra hf
  have heq : ∀ᶠ n in atTop, u (φ n) = x :=
    hx ((isolated x hf).mem_nhds (Set.mem_singleton x))
  have hgt : ∀ᶠ n in atTop, idx x < idx (u (φ n)) :=
    hφ.tendsto_atTop.eventually (growth (idx x) hf)
  obtain ⟨n, hn, hlt⟩ := (heq.and hgt).exists
  rw [hn] at hlt
  exact (lt_irrefl _) hlt

end Q473.CE74.B2896PairB
