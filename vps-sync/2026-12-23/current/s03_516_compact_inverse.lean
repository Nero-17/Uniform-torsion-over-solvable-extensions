import Mathlib

namespace Q473.Compact516
open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (M : Submonoid G) (hM : (M : Set G) ∈ 𝓝 (1 : G))

include hM in
theorem inverse_mem {x : G} (hx : x ∈ M) : x⁻¹ ∈ M := by
  let f : ℕ → G := fun n => x ^ n
  obtain ⟨a, _, ha⟩ := (isCompact_univ : IsCompact (Set.univ : Set G))
    (show map f atTop ≤ Filter.principal (Set.univ : Set G) by simp)
  have visit (U : Set G) (hu : U ∈ 𝓝 a) (k : ℕ) :
      ∃ n ≥ k, f n ∈ U := by
    letI : NeBot (𝓝 a ⊓ map f atTop) := ha
    have htail : f '' Set.Ici k ∈ map f atTop := by
      apply mem_map.mpr
      exact mem_of_superset (Ici_mem_atTop k) (Set.subset_preimage_image f _)
    have hi : U ∩ f '' Set.Ici k ∈ 𝓝 a ⊓ map f atTop :=
      inter_mem (mem_inf_of_left hu) (mem_inf_of_right htail)
    obtain ⟨_, hy, n, hn, rfl⟩ := Filter.nonempty_of_mem hi
    exact ⟨n, hn, hy⟩
  have cont : Continuous (fun y : G × G => y.1⁻¹ * y.2) :=
    continuous_fst.inv.mul continuous_snd
  have near : {y : G × G | y.1⁻¹ * y.2 ∈ M} ∈ 𝓝 (a, a) :=
    (cont.tendsto (a, a)) (by simpa using hM : (M : Set G) ∈ 𝓝 (a⁻¹ * a))
  rw [nhds_prod_eq] at near
  obtain ⟨U, hu, V, hv, hsub⟩ := Filter.mem_prod_iff.mp near
  obtain ⟨n, _, hn⟩ := visit V hv 0
  obtain ⟨m, hm, hmU⟩ := visit U hu (n + 1)
  have hneg : (x ^ m)⁻¹ * x ^ n ∈ M :=
    hsub (show (f m, f n) ∈ U ×ˢ V from ⟨hmU, hn⟩)
  have h := M.mul_mem hneg (M.pow_mem hx (m - (n + 1)))
  rw [mul_assoc, ← pow_add, show n + (m - (n + 1)) = m - 1 by omega] at h
  have eq : x ^ m = x ^ (m - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] at h
  exact h

include hM in
theorem as_open_subgroup : ∃ H : OpenSubgroup G, (H : Set G) = (M : Set G) := by
  have op : IsOpen (M : Set G) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have cont : Continuous (fun y : G => x⁻¹ * y) := continuous_const.mul continuous_id
    have near : {y : G | x⁻¹ * y ∈ M} ∈ 𝓝 x :=
      (cont.tendsto x) (by simpa using hM : (M : Set G) ∈ 𝓝 (x⁻¹ * x))
    apply mem_of_superset near
    intro y hy
    simpa using M.mul_mem hx (show x⁻¹ * y ∈ M from hy)
  let H : Subgroup G := { M with inv_mem' := fun hx => inverse_mem M hM hx }
  exact ⟨⟨H, op⟩, rfl⟩

end Q473.Compact516
