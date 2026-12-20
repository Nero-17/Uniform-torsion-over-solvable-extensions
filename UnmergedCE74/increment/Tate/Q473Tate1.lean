import FiniteFrame53

namespace Q473Plus.Cad

/-- The marking points from the constant level module to the torsion.
Inverse precomposition makes change of marking a left action. -/
theorem levelThreeUniqueChange {d : ℕ} {T : Type*}
    [AddCommGroup T] [Module (ZMod 3) T]
    (m n : (Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] T) :
    ∃! g : (Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3),
      g.symm.trans m = n := by
  refine ⟨m.trans n.symm, ?_, ?_⟩
  · apply LinearEquiv.ext
    intro x
    change m (m.symm (n x)) = n x
    exact m.apply_symm_apply _
  · intro g h
    apply LinearEquiv.ext
    intro x
    have hx := DFunLike.congr_fun h (g x)
    change m (g.symm (g x)) = n (g x) at hx
    rw [g.symm_apply_apply] at hx
    change g x = n.symm (m x)
    -- Evaluating the equality at g x gives n (g x) = m x.
    rw [hx, n.symm_apply_apply]

end Q473Plus.Cad
