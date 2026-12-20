import NumericField
import Q473Plus.Effect.CutProductQuery
import Q473Plus.Effect.HeightRecipe
import Q473Plus.Effect.ChartPoint
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas GeometricFamily.Ranked.ChildTags
variable {K R Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [CommRing R] [Algebra K R] [DecidableEq R] [Field Ω] [Algebra K Ω]
  {machine : Nat.Partrec.Code} {solver : Input × ℤ →. Cut} (r : ChartReceipt K R machine solver)

def numericCutQuery : Query K (Fin r.arity) :=
  cutProductQuery (.coeff r.α) (localFormula r.x r.full r.sectionValue).val
    (fun i : Fin r.arity => .var i) r.out

theorem numericCutQuery_spec {T : Scheme.{0}} (u : Spec (CommRingCat.of R) ⟶ T)
    [IsOpenImmersion u] (z : Fin r.arity → Ω) (v : R →ₐ[K] Ω) (hz : ∀ i, v (r.x i) = z i) :
    Atlas.Query.holds id (numericCutQuery r) z ↔
      (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ u) (IsLocalRing.closedPoint Ω) ∉
        patchOpen u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue) := by
  rw [mul_comm]
  refine cutProductQuery_spec u (.coeff r.α) (localFormula r.x r.full r.sectionValue).val
    (fun i : Fin r.arity => .var i) r.out r.α r.sectionValue r.x z v.toRingHom ?_ ?_ ?_
  · simp [Formula.poly]
  · rw [expression_aeval,← show (fun i => v (r.x i)) = z from funext hz,
      ← expression_map,(localFormula r.x r.full r.sectionValue).property]
    rfl
  · intro i
    simp only [Formula.poly,MvPolynomial.aeval_X]
    exact (hz i).symm
end Q473Plus.Effect.Payload
