import Mathlib
namespace Q473Plus.Cad

theorem volume_closed_hu {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] (tower : ℕ → Subgroup Δ) (H : Subgroup Δ)
    (U : ℕ → Subgroup Δ) (compact : IsCompact (H : Set Δ))
    (down : Antitone U) (closedU : ∀ n, IsClosed (U n : Set Δ))
    (sep : ∀ x : Δ, (∀ n, x ∈ U n) → x = 1)
    (mem : ∀ n x, x ∈ tower n ↔ ∃ h ∈ H, h⁻¹ * x ∈ U n) :
    (⨅ n, tower n) = H := by
  apply le_antisymm
  · intro x hx
    by_contra hnot
    let O := fun n => {h : Δ | h⁻¹ * x ∉ U n}
    have op : ∀ n, IsOpen (O n) := fun n =>
      (closedU n).isOpen_compl.preimage
        (show Continuous (fun h : Δ => h⁻¹ * x) by fun_prop)
    have cover : (H : Set Δ) ⊆ ⋃ n, O n := by
      intro h hh
      apply Set.mem_iUnion.mpr
      by_contra hnone
      have hall : ∀ n, h⁻¹ * x ∈ U n := by
        intro n
        by_contra hn
        exact hnone ⟨n, hn⟩
      have heq : h = x := inv_mul_eq_one.mp (sep _ hall)
      exact hnot (heq ▸ (show h ∈ H from hh))
    obtain ⟨s, hs⟩ := compact.elim_finite_subcover O op cover
    obtain ⟨h, hh, hu⟩ := (mem (s.sup id) x).mp (Subgroup.mem_iInf.mp hx _)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hh)
    obtain ⟨his, hmiss⟩ := Set.mem_iUnion.mp hi
    exact hmiss (down (show i ≤ s.sup id from Finset.le_sup (f := id) his) hu)
  · intro x hx
    apply Subgroup.mem_iInf.mpr
    intro n
    exact (mem n x).mpr ⟨x, hx, by simp⟩

#print axioms volume_closed_hu
end Q473Plus.Cad