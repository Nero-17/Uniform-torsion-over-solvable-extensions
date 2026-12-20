import AtlasSection25Cover
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem equationQueryCover26 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {b c p r : ℕ} (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (n : live (equationCoordinates H) → ℕ)
    (e : Fin r ≃ Σ k, Fin (n k))
    (aff : ∀ k, IsAffineOpen (projectiveOpen (equationCoordinates H) k))
    [alg : ∀ k, Algebra L Γ(equationTarget H, projectiveOpen (equationCoordinates H) k)]
    [dom : ∀ k, IsDomain Γ(equationTarget H, projectiveOpen (equationCoordinates H) k)]
    [ft : ∀ k, Algebra.FiniteType L Γ(equationTarget H, projectiveOpen (equationCoordinates H) k)]
    (z : Fin c → L)
    (E : live (equationCoordinates H) → List (Formula K (Fin p ⊕ Fin c)))
    (u v : ∀ k, Fin (n k) → Formula K (Fin p ⊕ Fin c))
    (x : ∀ k, Fin p → Γ(equationTarget H, projectiveOpen (equationCoordinates H) k))
    (full : ∀ k, Algebra.adjoin L (Set.range (x k)) = ⊤)
    (rel : ∀ k, relations (x k) ((E k).map (specializeGraphParameter z)))
    (pass : ∀ k, Query.holds id (sectionCoverQuery19 (E k) (u k) (v k)) (algebraMap L Ω ∘ z)) :
    let s := fun k a => chartExpression (x k) (specializeGraphParameter z (u k a))
    let U := fun j => (equationTarget H).basicOpen (s (e j).1 (e j).2)
    (∀ j, Nonempty (U j)) ∧
    (∀ j, U j ≤ projectiveOpen (equationCoordinates H) (e j).1) ∧
    iSup U = ⊤ ∧ ∀ j, genericPoint (equationTarget H) ∈ U j := by
  intro s
  apply equationPrincipalCover25 H n s e
  intro k
  exact sectionCoverQuery19_realize (aff k) z (E k) (u k) (v k) (x k) (full k) (rel k) (pass k)
#print axioms equationQueryCover26
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
