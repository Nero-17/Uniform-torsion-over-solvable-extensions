import Mathlib

namespace Q473.CE74.Index2911
open Filter Topology

theorem level_index_tendsto {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (H : Subgroup G) (hc : IsClosed (H : Set G)) (hi : H.index = 0)
    (U : ℕ → Subgroup G) [∀ n, (U n).Normal]
    (ho : ∀ n, IsOpen (U n : Set G)) (hd : Antitone U)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V) :
    Tendsto (fun n => (H ⊔ U n).index) atTop atTop := by
  let L : ℕ → Subgroup G := fun n => H ⊔ U n
  have dec : Antitone L := fun _ _ h => sup_le le_sup_left ((hd h).trans le_sup_right)
  have fin (n : ℕ) : (L n).FiniteIndex := by
    letI : Finite (G ⧸ U n) := (U n).quotient_finite_of_isOpen (ho n)
    letI : (U n).FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
    exact Subgroup.finiteIndex_of_le (show U n ≤ L n from le_sup_right)
  have inter (x : G) (hx : ∀ n, x ∈ L n) : x ∈ H := by
    by_contra hn
    have cont : Continuous (fun z : G => x * z⁻¹) := continuous_const.mul continuous_inv
    have hv : (fun z : G => x * z⁻¹) ⁻¹' (H : Set G)ᶜ ∈ 𝓝 (1 : G) :=
      (hc.isOpen_compl.preimage cont).mem_nhds (by simpa using hn)
    obtain ⟨n, hn'⟩ := hb _ hv
    obtain ⟨y, hy, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show x ∈ H ⊔ U n from hx n)
    have hbad : x * z⁻¹ ∉ H := hn' hz
    exact hbad (by rw [← he, mul_inv_cancel_right]; exact hy)
  have step (n : ℕ) : ∃ m, L m < L n := by
    by_contra h
    have incl : L n ≤ H := by
      intro x hx
      apply inter x
      intro k
      have rev : L n ≤ L (max n k) := by
        by_contra hrev
        exact h ⟨max n k, lt_of_le_not_ge (dec (le_max_left _ _)) hrev⟩
      exact dec (le_max_right n k) (rev hx)
    have eq : L n = H := le_antisymm incl le_sup_left
    exact (fin n).index_ne_zero (by rw [eq, hi])
  have large (b : ℕ) : ∃ n, b ≤ (L n).index := by
    induction b with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := step n
      letI := fin m
      exact ⟨m, Nat.succ_le_of_lt (lt_of_le_of_lt hn (Subgroup.index_strictAnti hm))⟩
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := large b
  filter_upwards [eventually_ge_atTop n] with m hm
  letI := fin m
  exact hn.trans (Subgroup.index_antitone (dec hm))

#print axioms level_index_tendsto
end Q473.CE74.Index2911
