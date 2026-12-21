import MarkingDiagonalFreeNative104
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


def diagonalGal104 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (g : Γ)
    (z : MarkingPair104 V W Ω) : MarkingPair104 V W Ω :=
  (z.1.trans (σ g), postFree91 g g.injective z.2)

theorem diagonal_gal_commute104 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (g : Γ)
    (z : MarkingPair104 V W Ω) (u : V ≃ₗ[ZMod 3] V) :
    diagonalGal104 σ g (diagonal104 z u) = diagonal104 (diagonalGal104 σ g z) u := by
  apply Prod.ext
  · ext x
    rfl
  · apply Subtype.ext
    funext x
    rfl

#print axioms diagonal_gal_commute104
end Q473Plus.Lie.Grid.Model
