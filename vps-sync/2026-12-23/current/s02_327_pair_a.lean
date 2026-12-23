import Mathlib

namespace Q473.UniformLevel327
open Set

theorem uniformLevel {G L D I : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [SMul G L] [ContinuousSMul G L] [AddCommGroup D] [TopologicalSpace D]
    [Finite I] (K : ℕ → Subgroup G) (nested : Antitone K)
    (closed : ∀ n, IsClosed (K n : Set G))
    (gen : I → L) (proj : L →+ D) (hp : Continuous proj)
    (N : AddSubgroup D) (hN : IsOpen (N : Set D))
    (h : ∀ g : G, (∀ n, g ∈ K n) → ∀ i, proj (g • gen i - gen i) ∈ N) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ g ∈ K n, ∀ i, proj (g • gen i - gen i) ∈ N := by
  classical
  let U : Set G := ⋂ i, (fun g : G => proj (g • gen i - gen i)) ⁻¹' (N : Set D)
  have hu : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    have hc : Continuous (fun _ : G => gen i) := continuous_const
    have hd : Continuous (fun g : G => g • gen i - gen i) :=
      (continuous_id.smul hc).sub hc
    exact hN.preimage (hp.comp hd)
  let V : ℕ → Set G := fun n => U ∪ (K n : Set G)ᶜ
  have hv (n : ℕ) : IsOpen (V n) := hu.union (closed n).isOpen_compl
  have cover : univ ⊆ ⋃ n, V n := by
    intro g _
    by_cases hg : ∀ n, g ∈ K n
    · exact mem_iUnion.mpr ⟨0, Or.inl (mem_iInter.mpr fun i => h g hg i)⟩
    · push_neg at hg
      obtain ⟨n, hn⟩ := hg
      exact mem_iUnion.mpr ⟨n, Or.inr hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hv cover
  refine ⟨s.sup id, ?_⟩
  intro n hn g hg i
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hs (mem_univ g))
  obtain ⟨hks, hkg⟩ := mem_iUnion.mp hk
  have hkn : k ≤ n := le_trans (Finset.le_sup (f := id) hks) hn
  have gu : g ∈ U := Or.resolve_right hkg (fun hbad => hbad (nested hkn hg))
  exact mem_iInter.mp gu i

end Q473.UniformLevel327
