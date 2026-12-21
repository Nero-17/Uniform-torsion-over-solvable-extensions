import CadSelectedJoint30
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

set_option maxHeartbeats 2400000 in
theorem FramedSpectrum.selected_algebraic_joint31 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [Algebra.IsAlgebraic (IntermediateField.adjoin ℚ t) k] (ch : FramedSpectrum p I cfg pt E τ e t K)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : Algebra k R) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
      (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
        ∀ N : Subgroup G, IsOpen (N : Set G) →
        ∃ (R₀ D : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : Algebra.FiniteType K R₀)
          (_ : CommRing D) (_ : Algebra R₀ D) (_ : Module.Finite R₀ D)
          (_ : Algebra K D) (_ : IsScalarTower K R₀ D)
          (q₀ : k ⊗[K] R₀ ≃ₐ[k] R) (A : Type) (_ : CommRing A) (_ : Algebra K A)
          (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k) (ψ : D →ₐ[K] A)
          (u : A →ₐ[K] K) (z : D →ₐ[K] K),
          (∀ g : G, g ∈ (ρ x).range ⊔ N ↔ g • y = y) ∧
          (∀ g, g ∈ χ.range → g • y = y) ∧
          (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y) ∧
          (∀ b, (u b : k) = y b) ∧ z = u.comp ψ ∧
          (∀ b, (z b : k) = y (ψ b)) ∧
          (∀ a, (z (algebraMap R₀ D a) : k) = base x (q₀ (1 ⊗ₜ[K] a))) := by
  letI : Algebra.IsAlgebraic K k :=
    Algebra.IsAlgebraic.tower_top (K := ↥(IntermediateField.adjoin ℚ t)) (L := ↥K)
  letI : IsAlgClosure K k := ⟨inferInstance,inferInstance⟩
  letI : IsGalois K k := by constructor <;> infer_instance
  exact ch.selected_joint30 Z hz

end Q473Plus.Cad
