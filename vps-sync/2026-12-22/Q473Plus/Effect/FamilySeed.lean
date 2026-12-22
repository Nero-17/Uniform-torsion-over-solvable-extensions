import Q473Plus.Effect.BuildSeed
import Q473Plus.Effect.PowerSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 2000000
theorem familySeedAtlas {K : Type} [Field K] (a : Ranked K) (n : ℕ)
    [IsIntegral a.family.B] [GeometricallyIntegral a.family.π]
    [LocallyOfFiniteType a.family.t]
    [Smooth a.family.π]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (D : ℕ → ℕ)
    (bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < D i)
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred) :
    ∃ C : SeedAtlas a n, C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) := by
  have noeth : IsLocallyNoetherian a.family.B :=
    LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have := powerIntegral a.family n
  have := powerLocallyFinite a.family n
  refine buildSeedAtlas a n hr hd dim D bound ?_ fib
  intro i _ b
  have gi : GeometricallyIntegral (a.family.powers.p i) := by
    change GeometricallyIntegral (CategoryTheory.Limits.pullback.fst (a.family.stage i).2 a.family.π)
    infer_instance
  exact isIrreducible_iff_irreducibleSpace.mp
    ((a.family.powers.p i).isIrreducible_preimage (a.family.powers.p i).isOpenMap isIrreducible_singleton)
#print axioms familySeedAtlas
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
