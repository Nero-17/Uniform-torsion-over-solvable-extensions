import MarkingCoordinatesNative90
import MarkingTorsorMapNative85
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

def markingConjugate90 (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) :
    Γ →* (V ≃ₗ[ZMod 3] V) where
  toFun g := (b.trans (σ g)).trans b.symm
  map_one' := by
    ext x
    rw [map_one]
    exact b.symm_apply_apply x
  map_mul' g h := by
    ext x
    rw [map_mul]
    change b.symm (σ g (σ h (b x))) = b.symm (σ g (b (b.symm (σ h (b x)))))
    rw [b.apply_symm_apply]

theorem marking_galois90 (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (g : Γ) (p : V ≃ₗ[ZMod 3] W) :
    markingCoordinates90 b (p.trans (σ g)) =
      markingConjugate90 b σ g * markingCoordinates90 b p := by
  ext x
  change b.symm (σ g (p x)) = b.symm (σ g (b (b.symm (p x))))
  rw [b.apply_symm_apply]

theorem level_three_marking90
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ φ : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → Ω,
      (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W) x, φ (p.trans (σ g)) x = g (φ p x)) ∧
      (∀ p u x, φ (markingRight90 p u) x = φ p (u * x)) ∧
      (∀ p u, (∀ x, φ p (x * u) = φ p x) → u = 1) ∧
      Function.Injective φ := by
  letI : TopologicalSpace (V ≃ₗ[ZMod 3] V) := ⊥
  letI : DiscreteTopology (V ≃ₗ[ZMod 3] V) := ⟨rfl⟩
  have continuousConj : Continuous (fun f : W ≃ₗ[ZMod 3] W => (b.trans f).trans b.symm) :=
    continuous_of_discreteTopology
  have hc : Continuous (markingConjugate90 b σ) := continuousConj.comp cont
  exact marking_torsor_map85 (markingConjugate90 b σ) hc (markingCoordinates90 b)
    (fun g p => p.trans (σ g)) markingRight90 (marking_galois90 b σ)
    (marking_right_coordinates90 b)

#print axioms level_three_marking90
end Q473Plus.Lie.Grid.Model
