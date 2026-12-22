import Q473Plus.Effect.CommonSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
theorem seedFieldPresentation (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] :
    ∃ (m : ℕ) (w : Fin m → L) (F : List (Formula K (Fin m))),
      Algebra.adjoin K (Set.range w) = ⊤ ∧ relations w F := by
  let w := Module.finBasis K L
  obtain ⟨F,hF⟩ := finite_relations (K := K) (fun i => w i)
  refine ⟨_,w,F,?_,hF⟩
  apply top_unique
  intro x _
  have h : Submodule.span K (Set.range w) ≤ (Algebra.adjoin K (Set.range w)).toSubmodule :=
    Submodule.span_le.mpr Algebra.subset_adjoin
  exact h (by rw [w.span_eq]; trivial : x ∈ Submodule.span K (Set.range w))
#print axioms commonSeedField
#print axioms seedFieldPresentation
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
