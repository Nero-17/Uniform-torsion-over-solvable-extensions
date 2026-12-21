import MarkingCoordinatesNative90
namespace Q473Plus.Lie.Grid.Model
variable {V W E : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_graph_orbit90 (b : V ≃ₗ[ZMod 3] W)
    (φ : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → E)
    (shift : ∀ p u x, φ (markingRight90 p u) x = φ p (u*x))
    (p q : V ≃ₗ[ZMod 3] W) :
    ∃! u : V ≃ₗ[ZMod 3] V, markingRight90 p u = q ∧ ∀ x, φ q x = φ p (u*x) := by
  let e := markingCoordinates90 b
  have coords (u : V ≃ₗ[ZMod 3] V) : e (markingRight90 p u) = e p * u :=
    marking_right_coordinates90 b p u
  have hr : markingRight90 p ((e p)⁻¹ * e q) = q := by
    apply e.injective
    rw [coords,mul_inv_cancel_left]
  refine ⟨(e p)⁻¹ * e q, ⟨hr,?_⟩,?_⟩
  · intro x
    exact (congrArg (fun r => φ r x) hr.symm).trans (shift p _ x)
  · intro u hu
    have eq := congrArg e hu.1
    rw [coords] at eq
    exact (inv_mul_cancel_left (e p) u).symm.trans (congrArg (fun z => (e p)⁻¹ * z) eq)

#print axioms marking_graph_orbit90
end Q473Plus.Lie.Grid.Model
