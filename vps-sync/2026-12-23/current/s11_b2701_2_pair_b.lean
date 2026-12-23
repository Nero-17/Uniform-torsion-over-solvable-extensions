import Mathlib

namespace Q473.CE74.Adjoint2701B

/-- C indexes connected algebraic subgroups in characteristic zero.
The differential on the direct sum is written in ideal coordinates. -/
theorem connected_image {A B D C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] (d : (A × B) →+ D) (ad : A → D)
    (onIdeal : ∀ a, d (a, 0) = ad a)
    (onComplement : ∀ b, d (0, b) = 0)
    (lie : C → Set D) (rigid : Function.Injective lie)
    (image inner : C) (imageLie : lie image = Set.range d)
    (innerLie : lie inner = Set.range ad) : image = inner := by
  apply rigid
  rw [imageLie, innerLie]
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨a, ?_⟩
    have decom : (a, b) = (a, (0 : B)) + ((0 : A), b) := by simp
    rw [decom, map_add, onIdeal, onComplement, add_zero]
  · rintro ⟨a, rfl⟩
    exact ⟨(a, 0), onIdeal a⟩

end Q473.CE74.Adjoint2701B
