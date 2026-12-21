import MarkingDiagonalGalNative104
import MarkingRelativeNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem marking_transport_conjugate107 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (g : Γ)
    (p : V ≃ₗ[ZMod 3] W) (u : V ≃ₗ[ZMod 3] V) :
    markingRelative93 (markingRight90 p u) ((markingRight90 p u).trans (σ g)) =
      u⁻¹ * markingRelative93 p (p.trans (σ g)) * u := by
  ext x
  rfl

#print axioms marking_transport_conjugate107
end Q473Plus.Lie.Grid.Model
