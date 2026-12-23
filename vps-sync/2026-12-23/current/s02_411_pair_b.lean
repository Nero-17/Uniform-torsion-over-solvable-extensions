import Mathlib

namespace Q473.CE74.R411B
open Filter Topology

theorem stable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [Finite ι]
    (U : Submodule R M) (hu : IsOpen (U : Set M))
    (L : ℕ → Submodule R M) (g : ℕ → ι → M) (v : ι → M)
    (hU : ∀ n, U ≤ L n) (hg : ∀ n, L n = Submodule.span R (Set.range (g n)))
    (hv : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (v i))) :
    ∃ N : ℕ, ∀ n ≥ N, (L n).map U.mkQ = (L N).map U.mkQ ∧ L n = L N := by
  have he : ∀ᶠ n in atTop, ∀ i, g n i - v i ∈ U := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun n => g n i - v i) atTop (𝓝 (v i - v i)) :=
      (hv i).sub tendsto_const_nhds
    have hm : v i - v i ∈ (U : Set M) := by rw [sub_self]; exact U.zero_mem
    exact ht (hu.mem_nhds hm)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have incl : ∀ a b : ℕ, N ≤ a → N ≤ b → L a ≤ L b := by
    intro a b ha hb
    rw [hg a]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hd : g a i - g b i ∈ U := by
      simpa only [sub_sub_sub_cancel_right] using U.sub_mem (hN a ha i) (hN b hb i)
    have hm : g b i ∈ L b := by
      rw [hg b]
      exact Submodule.subset_span ⟨i, rfl⟩
    change g a i ∈ L b
    simpa only [sub_add_cancel] using (L b).add_mem (hU b hd) hm
  refine ⟨N, fun n hn => ?_⟩
  have eq := le_antisymm (incl n N hn le_rfl) (incl N n le_rfl hn)
  exact ⟨congrArg (fun S : Submodule R M => S.map U.mkQ) eq, eq⟩

end Q473.CE74.R411B
