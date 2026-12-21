import MarkingDiagonalGalNative104
import MarkingRelativeNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem moment_transport104
    (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (desc : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      a (p.trans (σ g)) = postFree91 g g.injective (a p))
    (shift : ∀ p u, a (markingRight90 p u) = shiftFree91 (a p) u)
    (g : Γ) (p : V ≃ₗ[ZMod 3] W) :
    ∃! u, diagonal104 (p,a p) u = diagonalGal104 σ g (p,a p) := by
  let u := markingRelative93 p (p.trans (σ g))
  have hu : markingRight90 p u = p.trans (σ g) := by
    ext x
    exact p.apply_symm_apply (σ g (p x))
  have he : diagonal104 (p,a p) u = diagonalGal104 σ g (p,a p) := by
    refine Prod.ext hu ?_
    change shiftFree91 (a p) u = postFree91 g g.injective (a p)
    rw [← shift,hu,desc]
  exact ⟨u,he,fun t ht => (diagonal_laws104 (p,a p) t u).2.2 (ht.trans he.symm)⟩

#print axioms moment_transport104
end Q473Plus.Lie.Grid.Model
