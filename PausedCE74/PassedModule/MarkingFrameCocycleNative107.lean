import MarkingDiagonalGalNative104
import MarkingRelativeNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem marking_cocycle107 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (z : MarkingPair104 V W Ω)
    (u : Γ → (V ≃ₗ[ZMod 3] V))
    (hu : ∀ g, diagonal104 z (u g) = diagonalGal104 σ g z) (g h : Γ) :
    u (g*h) = u g * u h := by
  apply (diagonal_laws104 z _ _).2.2
  rw [hu, ← (diagonal_laws104 z (u g) (u h)).2.1, hu,
    ← diagonal_gal_commute104, hu]
  unfold diagonalGal104
  rw [map_mul]
  rfl

#print axioms marking_cocycle107
end Q473Plus.Lie.Grid.Model
