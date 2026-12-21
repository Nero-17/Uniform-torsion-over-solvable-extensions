import CadSelectedRationalFiber29
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

set_option maxHeartbeats 2400000 in
theorem FramedSpectrum.selected_algebraic_fiber30 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [Algebra.IsAlgebraic (IntermediateField.adjoin ℚ t) k]
    (ch : FramedSpectrum p I cfg pt E τ e t K)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ (U : Set C) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
        ∀ N : Subgroup G, IsOpen (N : Set G) →
        ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
          (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k),
          (∀ g : G, g ∈ (ρ x).range ⊔ N ↔ g • y = y) ∧
          (∀ g, g ∈ χ.range → g • y = y) ∧
          (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y) ∧
          ∃! z : A →ₐ[K] K, ∀ a, algebraMap K k (z a) = y a := by
  letI : Algebra.IsAlgebraic K k :=
    Algebra.IsAlgebraic.tower_top (K := ↥(IntermediateField.adjoin ℚ t)) (L := ↥K)
  letI : IsAlgClosure K k := ⟨inferInstance,inferInstance⟩
  letI : IsGalois K k := by constructor <;> infer_instance
  exact ch.selected_rational_fiber29 Z hz

end Q473Plus.Cad
