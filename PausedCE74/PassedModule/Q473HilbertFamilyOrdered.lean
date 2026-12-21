import Q473HilbertFamilyAlong
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)



theorem familyOrdered473 {p : X ⟶ Spec (.of K)} (F : H.Family p)
    (g : X ⟶ Y) [IsIso g] (eq : (H.classify p F).val = g)
    {L : Type} [Field L] [Algebra K L] {l : ℕ} (z : Fin l → markedPoints p L) :
    List.ofFn (fun i => (H.classify _ (H.fibre F (z i))).val) =
      List.ofFn (fun i => (z i).val ≫ g) ∧
    (List.ofFn (fun i => H.fibre F (z i))).length = l ∧
    ∀ i j, H.fibre F (z i) = H.fibre F (z j) ↔ z i = z j := by
  refine ⟨?_, List.length_ofFn, ?_⟩
  · apply congrArg List.ofFn
    funext i
    rw [H.naturality, eq]
  · intro i j
    constructor
    · intro e
      apply Subtype.ext
      apply (cancel_mono g).mp
      rw [← eq, ← H.naturality F (z i), ← H.naturality F (z j), e]
    · intro e
      rw [e]

theorem familyFromCharts473 (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (F : H.Family p)
    (glued : ∀ i, H.familyAlong473 F (U.f i) = families i)
    (g : X ⟶ Y) (hg : ∀ i, U.f i ≫ g = H.maps U p families i) :
    (H.classify p F).val = g := by
  apply U.hom_ext
  intro i
  rw [← H.classifyAlong473 F (U.f i), glued i, hg i] <;> rfl
end Q473Plus.Effect.Payload.FineHilbertRepresentation
