import Mathlib

namespace Q473Plus.Cad

/-- Uniform representatives for bounded-index subgroups of finitely many
components, including every conjugate of their images in the ambient group. -/
theorem finiteComponents53 {G I : Type*} [Group G] [Finite I]
    (s : I → Set (Subgroup G)) (d : ℕ)
    (hs : ∀ i, (s i).Finite)
    (hf : ∀ i, ∀ H ∈ s i,
      {K : Subgroup H | K.index ≠ 0 ∧ K.index ≤ d}.Finite) :
    ∃ t : Set (Subgroup G), t.Finite ∧
      ∀ i, ∀ H ∈ s i, ∀ K : Subgroup H, K.index ≠ 0 → K.index ≤ d →
        K.map H.subtype ∈ t ∧
        ∀ g : G, ∃ L ∈ t,
          (K.map H.subtype).map (MulAut.conj g).toMonoidHom =
            L.map (MulAut.conj g).toMonoidHom := by
  refine ⟨⋃ i, ⋃ H ∈ s i, (fun K : Subgroup H => K.map H.subtype) ''
    {K : Subgroup H | K.index ≠ 0 ∧ K.index ≤ d}, ?_, ?_⟩
  · exact Set.finite_iUnion fun i =>
      (hs i).biUnion fun H hH => (hf i H hH).image _
  · intro i H hH K hK hd
    suffices hmem : K.map H.subtype ∈ ⋃ j, ⋃ P ∈ s j,
        (fun U : Subgroup P => U.map P.subtype) ''
          {U : Subgroup P | U.index ≠ 0 ∧ U.index ≤ d} by
      exact ⟨hmem, fun _ => ⟨_, hmem, rfl⟩⟩
    exact Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem H
      (Set.mem_iUnion_of_mem hH ⟨K, ⟨hK, hd⟩, rfl⟩))

end Q473Plus.Cad
