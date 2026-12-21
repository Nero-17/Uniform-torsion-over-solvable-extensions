import RegularFreeLocusNative91
import MarkingConjugateNative90
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_free91
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ φ : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω),
      (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W), φ (p.trans (σ g)) =
        postFree91 g g.injective (φ p)) ∧
      (∀ p u, φ (markingRight90 p u) = shiftFree91 (φ p) u) := by
  obtain ⟨φ,desc,shift,_,inj⟩ := level_three_marking90 b σ cont
  have free (p : V ≃ₗ[ZMod 3] W) : φ p ∈ regularFree91 _ Ω := by
    intro u hu
    have eq : markingRight90 p u = p := inj (funext (fun x => (shift p u x).trans (hu x)))
    have h := congrArg (markingCoordinates90 b) eq
    rw [marking_right_coordinates90] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  refine ⟨fun p => ⟨φ p,free p⟩,?_,?_⟩
  · intro g p
    exact Subtype.ext (funext (desc g p))
  · intro p u
    exact Subtype.ext (funext (shift p u))

#print axioms marking_free91
end Q473Plus.Lie.Grid.Model
