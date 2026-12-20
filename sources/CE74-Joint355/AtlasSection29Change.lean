import AtlasSection28Change
import AtlasSection28Assemble
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 4000000
theorem projectiveRows29 {X : Scheme.{0}} [IsIntegral X] {b r : ℕ}
    (g : X ⟶ projective (Fin b)) (k : live g) (i : Fin r → live g)
    (s : Γ(X, projectiveOpen g k)) (t : ∀ j, Γ(X, projectiveOpen g (i j)))
    [Nonempty (X.basicOpen s)] [∀ j, Nonempty (X.basicOpen (t j))]
    (a : Fin b → X.functionField) (y : Fin r → Fin b → X.functionField)
    (ha : ∀ q : live g, a q.val = projectiveBasicValue28 g k s q)
    (hy : ∀ j (q : live g), y j q.val = projectiveBasicValue28 g (i j) (t j) q)
    (zero : ∀ l, (¬ ∃ q : live g, q.val = l) → a l = 0 ∧ ∀ j, y j l = 0) :
    (∀ j, a (i j).val ≠ 0) ∧ ∀ j l, y j l * a (i j).val = a l := by
  constructor
  · intro j
    rw [ha]
    exact (projectiveBasicChange28 g k (i j) s (t j) k).2
  · intro j l
    by_cases h : ∃ q : live g, q.val = l
    · obtain ⟨q,rfl⟩ := h
      rw [hy, ha, ha]
      exact (projectiveBasicChange28 g k (i j) s (t j) q).1
    · rw [(zero l h).1, (zero l h).2 j, zero_mul]
#print axioms projectiveRows29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
