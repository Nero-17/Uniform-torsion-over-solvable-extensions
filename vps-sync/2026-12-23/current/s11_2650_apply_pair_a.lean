import Mathlib

namespace Q473.CE74.Apply2650A

/-- W is the union of H-translates of the exponential chart.
C j denotes H U_j, with the closed neighbourhood basis interface. -/
theorem eventual_inter {G E : Type} [TopologicalSpace G]
    (N H W : Set G) (C : ℕ → Set G) (k : IsCompact N)
    (o : IsOpen W) (hw : H ⊆ W)
    (LN LH : Set E) (inc : LN ⊆ LH) (expAt : G → E → G)
    (chart : ∀ x ∈ N, x ∈ W → ∃ h ∈ H, ∃ v ∈ LN, x = expAt h v)
    (expH : ∀ h ∈ H, ∀ v ∈ LH, expAt h v ∈ H)
    (cl : ∀ j, IsClosed (C j)) (dec : Antitone C)
    (sep : (⋂ j, C j) = H) :
    ∃ m : ℕ, ∀ j ≥ m, N ∩ C j = N ∩ H := by
  classical
  let O : ℕ → Set G := fun j => W ∪ (C j)ᶜ
  have cov : N ⊆ ⋃ j, O j := by
    intro x _
    by_cases hx : x ∈ W
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
    by_contra h
    apply hx
    apply hw
    rw [← sep]
    apply Set.mem_iInter.mpr
    intro j
    by_contra hj
    exact h (Set.mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  obtain ⟨s, hs⟩ := k.elim_finite_subcover O
    (fun j => o.union (cl j).isOpen_compl) cov
  refine ⟨s.sup id, ?_⟩
  intro j hj
  apply Set.Subset.antisymm
  · rintro x ⟨hn, hc⟩
    obtain ⟨i, hi, ho⟩ := Set.mem_iUnion₂.mp (hs hn)
    have hij : i ≤ j := le_trans (Finset.le_sup (f := id) hi) hj
    have hx : x ∈ W := Or.resolve_right ho (fun h => h (dec hij hc))
    obtain ⟨a, ha, v, hv, rfl⟩ := chart x hn hx
    exact ⟨hn, expH a ha v (inc hv)⟩
  · rintro x ⟨hn, hh⟩
    rw [← sep] at hh
    exact ⟨hn, Set.mem_iInter.mp hh j⟩

end Q473.CE74.Apply2650A
