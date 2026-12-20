import NumericCut
import Q473Plus.Effect.QueryProjection
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query GeometricFamily.Ranked.ChildTags
variable {K R Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [CommRing R] [Algebra K R] [DecidableEq R] [Field Ω] [Algebra K Ω] {n : ℕ}
  {machine : Nat.Partrec.Code} {solver : Input × ℤ →. Cut} (r : ChartReceipt K R machine solver)
  (edge : Query K (Fin r.arity ⊕ Fin n))

def numericEdgeQuery : Query K (Fin n) :=
  outsideChartSet 1 (stepImage (patchBase r.eqs) edge (outsideChartSet 1 (numericCutQuery r)))

theorem numericEdgeQuery_spec {T : Scheme.{0}} (u : Spec (CommRingCat.of R) ⟶ T)
    [IsOpenImmersion u] (y : Fin n → Ω) (x : T)
    (sound : ∀ z : Fin r.arity → Ω, Atlas.Query.holds id edge (Sum.elim z y) →
      Atlas.Query.holds id (patchBase r.eqs) z →
      ∃ v : R →ₐ[K] Ω, (∀ i, v (r.x i) = z i) ∧
        (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ u) (IsLocalRing.closedPoint Ω) = x)
    (total : x ∈ Set.range u → ∃ z : Fin r.arity → Ω,
      Atlas.Query.holds id edge (Sum.elim z y) ∧ Atlas.Query.holds id (patchBase r.eqs) z) :
    Atlas.Query.holds id (numericEdgeQuery r edge) y ↔
      x ∉ patchOpen u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue) := by
  rw [numericEdgeQuery,outsideChartSet_spec id 1 rfl,stepImage_spec]
  constructor
  · intro no hit
    obtain ⟨z,he,hz⟩ := total (Set.image_subset_range _ _ hit)
    obtain ⟨v,hv,eq⟩ := sound z he hz
    apply no
    refine ⟨z,he,hz,?_⟩
    rw [outsideChartSet_spec id 1 rfl,numericCutQuery_spec r u z v hv,eq,not_not]
    exact hit
  · rintro miss ⟨z,he,hz,hit⟩
    obtain ⟨v,hv,eq⟩ := sound z he hz
    rw [outsideChartSet_spec id 1 rfl,numericCutQuery_spec r u z v hv,eq,not_not] at hit
    exact miss hit
end Q473Plus.Effect.Payload
