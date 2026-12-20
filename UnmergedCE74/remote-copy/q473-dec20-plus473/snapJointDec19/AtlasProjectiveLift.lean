import AtlasDominantSpec

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

theorem dominantTargetLift {X Y T S : Scheme.{0}}
    (p : X ⟶ S) (q : Y ⟶ S) (t : T ⟶ S)
    (k : Y ⟶ T) [IsOpenImmersion k] (hk : k ≫ t = q)
    (f : X ⟶ T) [IsDominant f] (hf : f ≫ t = p)
    (sub : Set.range f ⊆ Set.range k) :
    ∃ φ : X ⟶ Y, IsDominant φ ∧ φ ≫ q = p ∧ φ ≫ k = f := by
  let φ := IsOpenImmersion.lift k f sub
  have eq : φ ≫ k = f := IsOpenImmersion.lift_fac k f sub
  haveI : IsDominant (φ ≫ k) := eq.symm ▸ (inferInstance : IsDominant f)
  refine ⟨φ, IsDominant.of_comp_of_isOpenImmersion φ k, ?_, eq⟩
  rw [← hk, ← Category.assoc, eq, hf]

#print axioms dominantTargetLift
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
