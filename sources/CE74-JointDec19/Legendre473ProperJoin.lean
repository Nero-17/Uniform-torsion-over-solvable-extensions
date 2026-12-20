import Legendre473Proper
import Legendre473ProperDesc
import Legendre473ProperPreimage

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory Polynomial

set_option backward.isDefEq.respectTransparency false

theorem legendre_proper_of_line {P : Scheme.{0}}
    (q : P ⟶ Spec (CommRingCat.of ℚ)) [IsProper q]
    (i : Bool → (Spec (CommRingCat.of ℚ[X]) ⟶ P)) [∀ b, IsOpenImmersion (i b)]
    (cover : ∀ z : P, ∃ b, z ∈ Set.range (i b))
    (base : ∀ b, i b ≫ q = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))
    (compat : glueLeft ≫ chartProjection false ≫ i false =
      glueRight ≫ chartProjection true ≫ i true)
    (inter : ∀ b (z : Spec (CommRingCat.of ℚ[X])), i b z ∈ Set.range (i (!b)) →
      z ∈ PrimeSpectrum.basicOpen (X : ℚ[X])) :
    IsProper legendreToBase := by
  let U : P.OpenCover := {
    I₀ := Bool
    X := fun _ => Spec (CommRingCat.of ℚ[X])
    f := i
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨cover, fun b => inferInstanceAs (IsOpenImmersion (i b))⟩ }
  have comm : ∀ b, legendreIn b ≫ legendreProjection i compat =
      chartProjection b ≫ i b := by
    intro b
    cases b
    · exact legendreInl_projection i compat
    · exact legendreInr_projection i compat
  rw [← legendreProjection_toBase i compat q base]
  exact proper_of_chart_squares (legendreProjection i compat) q U
    (fun b : Bool => Spec (CommRingCat.of (Chart b))) legendreIn chartProjection
    (legendre_projection_square _ i comm inter) chartProjection_finite

end Q473.Legendre473
