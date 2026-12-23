import Mathlib

namespace Q473.CE74.Restriction350A

/-- L is the lattice of invariant subspaces for the normal subgroup.
Finite dimension gives descending chain termination. Normality lets
each group element transport this lattice by an order isomorphism. -/
theorem restriction {L G : Type} [CompleteLattice L] [Group G]
    (wf : WellFounded ((· < ·) : L → L → Prop))
    (t : G → L ≃o L) (mul : ∀ g h x, t g (t h x) = t (g * h) x)
    (simple : Set L)
    (span : sSup simple = ⊤)
    (stable : ∀ a ∈ simple, ∀ g, t g a = a)
    (irreducible : ∀ a ∈ simple, ∀ b : L, b ≤ a → b ≠ ⊥ →
      (∀ g, t g b = b) → b = a) :
    sSup {x : L | x ≠ ⊥ ∧ ∀ y, y < x → y = ⊥} = ⊤ := by
  apply top_unique
  rw [← span]
  apply sSup_le
  intro a ha
  by_cases zero : a = ⊥
  · rw [zero]; exact bot_le
  let S : Set L := {x | x ≤ a ∧ x ≠ ⊥}
  have ne : S.Nonempty := ⟨a, le_rfl, zero⟩
  let x := wf.min S ne
  have hx : x ≤ a ∧ x ≠ ⊥ := wf.min_mem S ne
  have minimal : ∀ y, y < x → y = ⊥ := by
    intro y hy
    by_contra h
    exact wf.not_lt_min S (show y ∈ S from ⟨hy.le.trans hx.1, h⟩) hy
  let b := ⨆ g : G, t g x
  have le : b ≤ a := by
    apply iSup_le
    intro g
    exact (t g).monotone hx.1 |>.trans (stable a ha g).le
  have nz : ∀ g, t g x ≠ ⊥ := by
    intro g h
    exact hx.2 ((t g).injective (h.trans (map_bot (t g)).symm))
  have nonzero : b ≠ ⊥ := by
    intro h
    exact nz 1 (bot_unique ((le_iSup (fun g => t g x) 1).trans h.le))
  have inv : ∀ g, t g b = b := by
    intro g
    unfold b
    rw [OrderIso.map_iSup]
    apply le_antisymm
    · apply iSup_le
      intro k
      rw [mul]
      exact le_iSup (fun h => t h x) (g * k)
    · apply iSup_le
      intro k
      exact le_iSup_of_le (g⁻¹ * k) (by rw [mul, mul_inv_cancel_left])
  rw [← irreducible a ha b le nonzero inv]
  apply iSup_le
  intro g
  apply le_sSup
  refine ⟨nz g, ?_⟩
  intro y hy
  have lt : (t g).symm y < x := by
    simpa using (t g).symm.strictMono hy
  simpa using congrArg (t g) (minimal _ lt)

end Q473.CE74.Restriction350A
