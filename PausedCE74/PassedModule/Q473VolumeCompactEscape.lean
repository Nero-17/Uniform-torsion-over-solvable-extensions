import Q473VolumeGroupCosetDecay

open Filter Topology
namespace Q473Plus.Cad

theorem volume_compact_escape {G P : Type} [Group G] [Group P]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (N : ℕ → Subgroup G) (anti : Antitone N) (hc : ∀ n, IsClosed (N n : Set G))
    (π : G →* P) (kernel : ∀ x : G, (∀ n, x ∈ N n) → π x = 1)
    (g : G) (hg : π g ≠ 1) :
    ∀ᶠ n in atTop, ∀ x : G, x⁻¹ * (g * x) ∉ N n := by
  let U := fun n => {x : G | x⁻¹ * (g * x) ∉ N n}
  have op : ∀ n, IsOpen (U n) := fun n =>
    (hc n).isOpen_compl.preimage (show Continuous (fun x : G => x⁻¹ * (g * x)) by fun_prop)
  have cover : (Set.univ : Set G) ⊆ ⋃ n, U n := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_contra h
    have hmem : ∀ n, x⁻¹ * (g * x) ∈ N n := by
      intro n
      by_contra hn
      exact h ⟨n, hn⟩
    have hz := kernel _ hmem
    rw [map_mul, map_inv, map_mul, inv_mul_eq_one] at hz
    exact hg (mul_right_cancel (hz.symm.trans (one_mul _).symm))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  exact hxi (anti (show i ≤ n from (Finset.le_sup (f := id) his).trans hn) hx)

#print axioms volume_compact_escape
end Q473Plus.Cad
