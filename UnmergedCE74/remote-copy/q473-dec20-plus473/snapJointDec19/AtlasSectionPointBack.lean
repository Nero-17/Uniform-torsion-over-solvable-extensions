import AtlasSectionPointEval
import AtlasSectionReverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [CommRing R] [Algebra L R] [IsDomain R] [Algebra.FiniteType L R] {n c : ℕ}
theorem sectionPointBack (a : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
    (x : Fin n → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter a)))
    (r : R) (hr : r = chartExpression x (specializeGraphParameter a w)) (hn : r ≠ 0) :
    Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ a) := by
  obtain ⟨v, hv⟩ := section_geometric_value L Ω R r hn
  apply (sectionPointQuery_spec a E w).mpr
  refine ⟨fun i => v (x i), (patch_points x full _ rel _).mpr ⟨v, fun i => rfl⟩, ?_⟩
  rw [hr, expression_map v x] at hv
  exact hv
#print axioms sectionPointBack
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
