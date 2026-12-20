import HilbertGlobalData

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

set_option maxHeartbeats 4500000

theorem globalInverse {K L : Type} [Field K] [Field L] [Algebra K L]
    {Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) {n r : ℕ}
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (embed : ∀ y : markedPoints q L, (V (pullback u y.val) ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (action : ∀ y, HilbertFrameAction (id : K → K) orbit (embed y))
    (point : {z : Fin n → L // Query.holds (id : K → K) valid z} → markedPoints q L)
    (frame : ∀ z, V (pullback u (point z).val) ≃ₗ[L] (Fin r → L))
    (roundtrip : ∀ z, embed (point z) (frame z) = z.val)
    (legal : ∀ y a, Query.holds (id : K → K) valid (embed y a))
    (forget : ∀ y y' a b, embed y a = embed y' b → y = y') :
    ∃ decode : {z : Fin n → L // Query.holds (id : K → K) valid z} →
        H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))),
      (∀ y a, ∃ h : Query.holds (id : K → K) valid (embed y a),
        H.classify _ (decode ⟨_, h⟩) = y) ∧
      (∀ z, ∃ a, Query.holds (id : K → K) orbit
        (Sum.elim (embed (H.classify _ (decode z)) a) z.val)) := by
  let decode := fun z => (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).symm (point z)
  have eq : ∀ z, H.classify _ (decode z) = point z :=
    fun z => Equiv.apply_symm_apply _ _
  refine ⟨decode, ?_, ?_⟩
  · intro y a
    refine ⟨legal y a, (eq _).trans ?_⟩
    exact forget _ y _ a (roundtrip ⟨embed y a, legal y a⟩)
  · intro z
    rw [eq z]
    refine ⟨frame z, ?_⟩
    have h := (action (point z)).action.1 (frame z) (frame z)
    rw [roundtrip z] at h ⊢
    exact h

end Q473Plus.Effect.Payload.FineHilbertRepresentation
