import HilbertInterpCoordinates
import HilbertUniversalEval
import HilbertFrameAction

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

set_option maxHeartbeats 4000000

theorem realInterp {K L R : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n r : ℕ} (c : R → K) (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (D : PresentationCode R n)
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
      (V T ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (s : T' ⟶ E)
      (t : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] (Fin r → L)),
      encode T' s t ((sections e).trans b) = encode T (e.hom ≫ s) (e.hom ≫ t) b)
    (frame : ∀ a : hilbertChartPoints U p L,
      V (pullback (pullback.snd u (H.maps U p families a.1)) a.2.val) ≃ₗ[L] (Fin r → L))
    (localCode : hilbertChartPoints U p L → Fin D.1 → L)
    (overlap : ∀ a b, localCode a = localCode b ↔ a.2.val ≫ U.f a.1 = b.2.val ≫ U.f b.1)
    (cover : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ a, localCode a = x)
    (graph : ∀ a : hilbertChartPoints U p L, Joint.relation D.2.2.2 c
      (encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
        pullback.fst u (H.maps U p families a.1))
        (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (frame a)) (localCode a))
    [∀ y : markedPoints q L, FiniteDimensional L (V (pullback u y.val))]
    (dim : ∀ y : markedPoints q L, Module.finrank L (V (pullback u y.val)) = r)
    (action : ∀ y : markedPoints q L, HilbertFrameAction c orbit
      (encode _ (pullback.fst u y.val) (pullback.snd u y.val)))
    (decode : {z : Fin n → L // Query.holds c valid z} →
      H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (sound : ∀ (y : markedPoints q L) (a : V (pullback u y.val) ≃ₗ[L] (Fin r → L)),
      ∃ h : Query.holds c valid (encode _ (pullback.fst u y.val) (pullback.snd u y.val) a),
        H.classify _ (decode ⟨_, h⟩) = y)
    (realize : ∀ z : {z : Fin n → L // Query.holds c valid z},
      let y := H.classify _ (decode z)
      ∃ a, Query.holds c orbit (Sum.elim
        (encode _ (pullback.fst u y.val) (pullback.snd u y.val) a) z.val)) :
    Nonempty (HilbertChartInterpretation U p q (H.maps U p families) c valid orbit D L) := by
  refine hilbert_interp_coordinates U p q (H.maps U p families) c valid orbit D
    (fun a => encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
      pullback.fst u (H.maps U p families a.1))
      (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (frame a))
    localCode overlap cover graph (Fin r → L) (fun y => V (pullback u y.val))
    (fun y => encode _ (pullback.fst u y.val) (pullback.snd u y.val))
    (hilbertFrames (fun y : markedPoints q L => V (pullback u y.val)) dim)
    (fun y => (action y).change) (fun y => (action y).reflect) ?_ ?_
    (H.universalEvaluation u U p families V sections encode invariant frame)
  · intro y z a b eq
    obtain ⟨h₁,e₁⟩ := sound y a
    obtain ⟨h₂,e₂⟩ := sound z b
    exact e₁.symm.trans ((congrArg (fun t => H.classify _ (decode t))
      (Subtype.ext eq)).trans e₂)
  · intro z
    constructor
    · intro hz
      let y : markedPoints q L := H.classify _ (decode ⟨z,hz⟩)
      obtain ⟨a,ha⟩ := realize ⟨z,hz⟩
      obtain ⟨b,hb⟩ := (action y).reflect a z ha
      exact ⟨y,a.trans b,hb⟩
    · rintro ⟨y,a,rfl⟩
      exact (sound y a).choose

end Q473Plus.Effect.Payload.FineHilbertRepresentation
