import MarkingDiagonalGalNative104
import MarkingOrbitRelNative111
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


def orbitGal111 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (g : Γ) :
    Quotient (markingOrbit111 V W Ω) → Quotient (markingOrbit111 V W Ω) :=
  Quotient.map (diagonalGal104 σ g) (by
    intro z y h
    obtain ⟨u,hu⟩ := h
    exact ⟨u,(diagonal_gal_commute104 σ g z u).symm.trans (congrArg (diagonalGal104 σ g) hu)⟩)

theorem orbit_gal_mul111 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (g h : Γ)
    (x : Quotient (markingOrbit111 V W Ω)) :
    orbitGal111 σ (g*h) x = orbitGal111 σ g (orbitGal111 σ h x) := by
  refine Quotient.inductionOn x ?_
  intro z
  apply congrArg (Quotient.mk (markingOrbit111 V W Ω))
      (show diagonalGal104 σ (g*h) z = diagonalGal104 σ g (diagonalGal104 σ h z) from by
        unfold diagonalGal104
        rw [map_mul]
        rfl)

#print axioms orbit_gal_mul111
end Q473Plus.Lie.Grid.Model
