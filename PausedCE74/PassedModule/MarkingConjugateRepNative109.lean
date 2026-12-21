import MarkingDiagonalGalNative104
import MarkingRelativeNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


def markingRep109 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (p : V ≃ₗ[ZMod 3] W) :
    Γ →* (V ≃ₗ[ZMod 3] V) where
  toFun g := markingRelative93 p (p.trans (σ g))
  map_one' := by
    rw [map_one]
    ext x
    exact p.symm_apply_apply x
  map_mul' g h := by
    rw [map_mul]
    ext x
    change p.symm (σ g (σ h (p x))) = p.symm (σ g (p (p.symm (σ h (p x)))))
    rw [p.apply_symm_apply]

theorem marking_rep_transport109 (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (p : V ≃ₗ[ZMod 3] W) (g : Γ) :
    markingRight90 p (markingRep109 σ p g) = p.trans (σ g) := by
  ext x
  exact p.apply_symm_apply (σ g (p x))

#print axioms marking_rep_transport109
end Q473Plus.Lie.Grid.Model
