import AtlasSectionPointBack

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query AlgebraicGeometry

theorem sectionDenHits19 {K L Ω J : Type} [Field K] [Field L] [Field Ω]
    [IsAlgClosed Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {X : Scheme.{0}} (V : J → X.Opens)
    [∀ j, Algebra L Γ(X, V j)] [∀ j, IsDomain Γ(X, V j)]
    [∀ j, Algebra.FiniteType L Γ(X, V j)]
    {c : ℕ} {n : J → ℕ} (a : Fin c → L)
    (E : ∀ j, List (Formula K (Fin (n j) ⊕ Fin c)))
    (w : ∀ j, Formula K (Fin (n j) ⊕ Fin c))
    (x : ∀ j, Fin (n j) → Γ(X, V j))
    (full : ∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤)
    (rel : ∀ j, relations (x j) ((E j).map (specializeGraphParameter a)))
    (s : ∀ j, Γ(X, V j))
    (rep : ∀ j, s j = chartExpression (x j) (specializeGraphParameter a (w j)))
    (live : ∀ j, Nonempty (X.basicOpen (s j))) :
    ∀ j, Query.holds id (sectionPointQuery (E j) (w j)) (algebraMap L Ω ∘ a) := by
  intro j
  refine sectionPointBack a (E j) (w j) (x j) (full j) (rel j) (s j) (rep j) ?_
  intro hz
  obtain ⟨p, hp⟩ := Classical.choice (live j)
  rw [hz] at hp
  simpa using hp

#print axioms sectionDenHits19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
