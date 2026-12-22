import Q473Plus.Effect.RankedChartFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
theorem sameRankAtlas {K : Type} [Field K] (d : Ranked K)
    [LocallyOfFiniteType d.family.t] [IsIntegral d.family.B]
    [GeometricallyIntegral d.family.π] [Smooth d.family.π]
    (hr : 0 < d.r) (hd : 0 < d.d)
    (dim : topologicalKrullDim d.family.B ≤ d.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(d.family.π ⁻¹' {b}) < d.r)
    (transfer : ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [LocallyOfFiniteType f] {r : ℕ},
      (∀ b, topologicalKrullDim ↥(f ⁻¹' {b}) < r) →
      ∀ (E : Type) [Field E] (x : Spec (CommRingCat.of E) ⟶ X),
        topologicalKrullDim ↥(pullback x f) ≤ r.pred)
    (n : ℕ) : ∃ C : SeedAtlas d n, C.chart ≫ (d.family.powers.q n ≫ d.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) := by
  exact finiteDimensionSeedAtlas d n hr hd dim (fun i _ =>
    stageFibreDimension d.family d.r.pred (transfer d.family.π bd) i)
#print axioms sameRankAtlas
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
