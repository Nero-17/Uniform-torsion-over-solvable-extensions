import Q473Tate1

namespace Q473Plus.Cad

variable {d : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod 3) T]

/-- Coordinates on the three-torsion identify its marking fiber with
the full linear group, with no restriction on the Weil form. -/
def levelThreeFiberCoordinates
    (c : T ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3)) :
    ((Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] T) ≃
      ((Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3)) where
  toFun m := m.trans c
  invFun a := a.trans c.symm
  left_inv m := by
    apply LinearEquiv.ext
    intro x
    exact c.symm_apply_apply (m x)
  right_inv a := by
    apply LinearEquiv.ext
    intro x
    exact c.apply_symm_apply (a x)

theorem levelThreeFiberChange
    (c : T ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3))
    (m n : (Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] T) :
    ∃! g : (Fin (2 * d) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2 * d) → ZMod 3),
      g.symm.trans m = n ∧
      g.symm.trans (levelThreeFiberCoordinates c m) = levelThreeFiberCoordinates c n := by
  obtain ⟨g, hg, hu⟩ := levelThreeUniqueChange m n
  refine ⟨g, ⟨hg, ?_⟩, fun a ha => hu a ha.1⟩
  rw [← hg]
  apply LinearEquiv.ext
  intro x
  rfl

end Q473Plus.Cad
