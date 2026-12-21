import MarkingShiftDescendNative108
import MarkingFrameFiberNative107
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_rational_fiber108 [Fintype (V ≃ₗ[ZMod 3] W)]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      {y : MarkingPair104 V W Ω |
        (fun i => algebraMap K Ω (z i)) = finiteMoments94 a y.1 y.2} =
          Set.range (fun p => (p,a p)) ∧
      (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
        a (p.trans (σ g)) = postFree91 g g.injective (a p)) ∧
      (∀ p u, a (markingRight90 p u) = shiftFree91 (a p) u) ∧
      (∀ g p, ∃! u, diagonal104 (p,a p) u = diagonalGal104 σ g (p,a p)) := by
  obtain ⟨a,z,hz,desc,shift,transport⟩ := moment_shift_descend108 b σ cont
  refine ⟨a,z,?_,desc,shift,transport⟩
  have hb : (fun i => algebraMap K Ω (z i)) = finiteMoments94 a b (a b) :=
    funext (hz b)
  rw [hb]
  exact marking_frame_fiber107 a shift b

#print axioms marking_rational_fiber108
end Q473Plus.Lie.Grid.Model
