import AtlasSectionQuery19
import AtlasSectionPointBack
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
theorem sectionQueriesOfRings19 {K : Type} [Field K] [Algebra K ℂ]
    {b c m r : ℕ} (z : Fin c → ℂ)
    (E : List (Formula K (Fin b ⊕ Fin c))) (N : Formula K (Fin b ⊕ Fin c))
    (F : Fin r → List (Formula K (Fin m ⊕ Fin c)))
    (l s i j : Fin r → Fin m)
    {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (x : Fin b → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (hne : chartExpression x (specializeGraphParameter z N) ≠ 0)
    (A : Fin r → Type) [∀ a, CommRing (A a)] [∀ a, Algebra ℂ (A a)]
    (u : ∀ a, Fin m → A a)
    (gen : ∀ a, Algebra.adjoin ℂ (Set.range (u a)) = ⊤)
    (ideal : ∀ a, relations (u a) ((F a).map (specializeGraphParameter z)))
    (cross : ∀ a, u a (l a) * u a (i a) = u a (s a) * u a (j a)) :
    Query.holds id (sectionPointQuery E N) z ∧
    ∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a)) z := by
  obtain ⟨v,hv⟩ := section_geometric_value ℂ ℂ R _ hne
  refine sectionQueriesOfCoordinates z E N F l s i j (fun a => v (x a))
    ((patch_points x full _ rel _).mpr ⟨v,fun _ => rfl⟩) ?_ ?_
  · rw [expression_map v x] at hv
    exact hv
  intro a y hy
  obtain ⟨φ,hφ⟩ := (patch_points (u a) (gen a) _ (ideal a) y).mp hy
  simpa only [map_mul,hφ] using congrArg φ (cross a)
#print axioms sectionQueriesOfRings19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
