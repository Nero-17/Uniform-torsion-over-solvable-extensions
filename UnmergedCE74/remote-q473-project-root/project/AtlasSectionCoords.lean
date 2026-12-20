import AtlasSectionEquations
import CommonPositiveHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473Plus.Effect.FiniteProof
variable {L Ω : Type} [Field L] [DecidableEq L] [Encodable L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200
theorem equation_section_coordinates
    {b : ℕ} (H : Fin b → List (Formula L (Fin b)))
    [IsIntegral (equationTarget H)]
    (solve : Query L Empty → Bool) (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ticket : ℕ) (pass : equationAtlasCheck solve H ticket = true)
    (U : (equationTarget H).Opens) [Nonempty U] (i : Fin b)
    (hi : U = (equationCoordinates H) ⁻¹ᵁ coordOpen i) :
    letI := baseField (equationBase H)
    ∃ x : Fin b → imageRing (equationBase H) U,
      Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x (H i) := by
  subst U
  classical
  obtain ⟨integ,sm,prop,closed,rels⟩ := equation_atlas_checked solve ref correct H ticket pass
  let π := equationBase H
  let g := equationCoordinates H
  let V := g ⁻¹ᵁ coordOpen i
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  let x : Fin b → Γ(equationTarget H,V) := fun l => g.app _ (coordRatio l i)
  have full : Algebra.adjoin L (Set.range x) = ⊤ := all_chart_generates π g (Equiv.refl _) i
  have rel : relations x (H i) := rels i
  exact ⟨fun j => imageEquiv π V (x j), section_equations_image π V (H i) x ⟨full,rel⟩⟩
#print axioms equation_section_coordinates
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

