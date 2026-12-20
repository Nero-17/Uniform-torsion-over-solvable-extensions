import AtlasSectionPointQuery
import Q473Plus.Effect.PatchRelations

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [CommRing R] [Algebra L R] {n c : ℕ}

theorem sectionPointEval (a : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
    (x : Fin n → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter a)))
    (ok : Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ a)) :
    ∃ v : R →ₐ[L] Ω, v (chartExpression x (specializeGraphParameter a w)) ≠ 0 := by
  obtain ⟨y, hy, hn⟩ := (sectionPointQuery_spec a E w).mp ok
  obtain ⟨v, hv⟩ := (patch_points x full _ rel y).mp hy
  refine ⟨v, ?_⟩
  rw [expression_map v x, show (fun i => v (x i)) = y from funext hv]
  exact hn

#print axioms sectionPointEval
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
