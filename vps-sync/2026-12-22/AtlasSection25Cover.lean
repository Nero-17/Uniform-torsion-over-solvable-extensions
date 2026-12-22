import AtlasSection24Values
import AtlasSectionCoverQuery19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200
theorem equationPrincipalCover25 {L : Type} [Field L] {b r : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (n : live (equationCoordinates H) → ℕ)
    (s : ∀ k, Fin (n k) → Γ(equationTarget H, projectiveOpen (equationCoordinates H) k))
    (e : Fin r ≃ Σ k, Fin (n k))
    (checked : ∀ k, (⨆ a, (equationTarget H).basicOpen (s k a)) =
      projectiveOpen (equationCoordinates H) k ∧
      ∀ a, Nonempty ((equationTarget H).basicOpen (s k a))) :
    let U := fun j => (equationTarget H).basicOpen (s (e j).1 (e j).2)
    (∀ j, Nonempty (U j)) ∧
    (∀ j, U j ≤ projectiveOpen (equationCoordinates H) (e j).1) ∧
    iSup U = ⊤ ∧ ∀ j, genericPoint (equationTarget H) ∈ U j := by
  intro U
  have ne (j : Fin r) : Nonempty (U j) := (checked (e j).1).2 (e j).2
  refine ⟨ne, fun j => (equationTarget H).basicOpen_le _, ?_, ?_⟩
  · apply top_unique
    rw [← projective_cover (equationCoordinates H)]
    apply iSup_le
    intro k
    rw [← (checked k).1]
    apply iSup_le
    intro a
    let W := fun q : Σ k, Fin (n k) => (equationTarget H).basicOpen (s q.1 q.2)
    have eq : U (e.symm ⟨k,a⟩) = W ⟨k,a⟩ :=
      congrArg W (e.apply_symm_apply ⟨k,a⟩)
    exact le_trans (le_of_eq eq.symm) (le_iSup U (e.symm ⟨k,a⟩))
  · intro j
    exact ((genericPoint_spec (equationTarget H)).mem_open_set_iff (U j).isOpen).mpr
      (by simpa using ne j)
#print axioms equationPrincipalCover25
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
