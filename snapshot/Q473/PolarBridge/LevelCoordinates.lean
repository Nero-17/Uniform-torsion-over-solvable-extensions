import Q473.PolarBridge.LevelField
import Q473.CountBridge.PolarLink

noncomputable section
namespace Q473.PolarBridge

/-- The free level module and the field coordinates of its points. The basis
indexes the torsion representation, while the coordinate functions generate
the field of definition of all its points. -/
structure LevelCoordinates (K L : Type) [Field K] [Field L] [Algebra K L] (N u : ℕ) where
  T : Type
  [add : AddCommGroup T]
  [modT : Module (ZMod (3 ^ u)) T]
  basis : Module.Basis (Fin N) (ZMod (3 ^ u)) T
  galois : (L ≃ₐ[K] L) →* (T ≃ₗ[ZMod (3 ^ u)] T)
  index : Type
  point : T → index → L
  equivariant : ∀ (σ : L ≃ₐ[K] L) (x : T) (j : index),
    σ (point x j) = point (galois σ x) j
  fieldGenerated : IntermediateField.adjoin K
    (Set.range (fun p : T × index => point p.1 p.2)) = ⊤

attribute [instance] LevelCoordinates.add LevelCoordinates.modT

namespace LevelCoordinates

variable {K L : Type} [Field K] [Field L] [Algebra K L] {N u : ℕ}
    (D : LevelCoordinates K L N u)

theorem killed (x : D.T) : (3 : ℕ) ^ u • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (3 ^ u)), ZMod.natCast_self, zero_smul]

def generators : Set L := Set.range (fun p : D.T × D.index => D.point p.1 p.2)

theorem generate [FiniteDimensional K L] : Algebra.adjoin K D.generators = ⊤ :=
  IntermediateField.adjoin_eq_top_iff.mp D.fieldGenerated

/-- Matrix coordinates for automorphisms of the given free module. -/
def matrixEquiv :
    (D.T ≃ₗ[ZMod (3 ^ u)] D.T) ≃* Matrix.GeneralLinearGroup (Fin N) (ZMod (3 ^ u)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod (3 ^ u)) D.T).symm.trans
    (Matrix.GeneralLinearGroup.toLin' D.basis).symm

def action (σ : L ≃ₐ[K] L) : Matrix.GeneralLinearGroup (Fin N) (ZMod (3 ^ u)) :=
  D.matrixEquiv (D.galois σ)

theorem coordinates (σ τ : L ≃ₐ[K] L) (h : D.action σ = D.action τ) :
    ∀ x ∈ D.generators, σ x = τ x := by
  have he : D.galois σ = D.galois τ := D.matrixEquiv.injective h
  rintro _ ⟨p, rfl⟩
  exact (D.equivariant σ p.1 p.2).trans
    ((congrArg (fun f : D.T ≃ₗ[ZMod (3 ^ u)] D.T => D.point (f p.1) p.2) he).trans
      (D.equivariant τ p.1 p.2).symm)

theorem faithful [FiniteDimensional K L] : Function.Injective D.action :=
  level_action_injective D.generators D.generate D.action D.coordinates

include D in
theorem degree_le [FiniteDimensional K L] [IsGalois K L] :
    Module.finrank K L ≤ Nat.card (Matrix.GeneralLinearGroup (Fin N) (ZMod (3 ^ u))) :=
  level_field_degree_le D.generators D.generate D.action D.coordinates

/-- Fix the embedding of the moduli base by its prescribed primitive pairing value. -/
theorem cyclotomic (_D : LevelCoordinates K L N u) (k : Type) [Field k]
    [Algebra ℚ k] [Algebra ℚ L] [IsCyclotomicExtension {3 ^ u} ℚ k]
    (ζ : L) (hζ : IsPrimitiveRoot ζ (3 ^ u)) :
    ∃ a : Algebra k L, letI := a
      IsScalarTower ℚ k L ∧ algebraMap k L (IsCyclotomicExtension.zeta (3 ^ u) ℚ k) = ζ :=
  Q473.CountBridge.cyclotomic_marking_algebra (3 ^ u) k L ζ hζ

end LevelCoordinates
end Q473.PolarBridge
