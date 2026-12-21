import CadSelectedFiber28
import CadFrameRationalPoint
import Q473Plus.Cad.EtaleFiber
import Q473Plus.Cad.FramedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

set_option maxHeartbeats 2400000 in
theorem FramedSpectrum.selected_rational_fiber29 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k]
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
  obtain ⟨U,G,ρ,hu,ne,hc,data⟩ := ch.selected_fiber28 Z hz
  refine ⟨U,G,ρ,hu,ne,hc,?_⟩
  intro x
  obtain ⟨χ,eq,level⟩ := data x
  refine ⟨χ,eq,?_⟩
  intro N op
  obtain ⟨A,cr,ka,act,y,stab,hχ,fixed⟩ := level N op
  refine ⟨A,cr,ka,act,y,stab,hχ,fixed,?_⟩
  apply affine_fixed_descent473 _ y (fun σ a => DFunLike.congr_fun (fixed σ) a)
  intro z hz'
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr hz')

end Q473Plus.Cad
