import HilbertFrameCheck

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {K R : Type} [Field K] {X Y : Scheme.{0}} {n : ℕ}

/-- Interpretation of the same finite code over an arbitrary geometric field. -/
structure HilbertChartInterpretation (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    (c : R → K) (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (D : PresentationCode R n) (L : Type) [Field L] [Algebra K L] where
  encode : markedPoints p L → Fin D.1 → L
  inj : Function.Injective encode
  image : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ y, encode y = x
  data : hilbertChartPoints U p L → Fin n → L
  rel : ∀ a, Joint.relation D.2.2.2 c (data a) (encode (chartImage U p a))
  W : Type
  [groupW : AddCommGroup W]
  [moduleW : Module L W]
  V : markedPoints q L → Type
  [groupV : ∀ y, AddCommGroup (V y)]
  [moduleV : ∀ y, Module L (V y)]
  embed : ∀ y, (V y ≃ₗ[L] W) → Fin n → L
  frames : ∀ y, Nonempty (V y ≃ₗ[L] W)
  change : ∀ y a (b : W ≃ₗ[L] W),
    Query.holds c orbit (Sum.elim (embed y a) (embed y (a.trans b)))
  reflect : ∀ y a z, Query.holds c orbit (Sum.elim (embed y a) z) →
    ∃ b : W ≃ₗ[L] W, embed y (a.trans b) = z
  forget : ∀ y z a b, embed y a = embed z b → y = z
  complete : ∀ z : Fin n → L, Query.holds c valid z ↔ ∃ y a, embed y a = z
  evaluation : ∀ a : hilbertChartPoints U p L,
    ∃ (y : markedPoints q L) (b : V y ≃ₗ[L] W), embed y b = data a ∧ a.2.val ≫ f a.1 = y.val

theorem recognize_hilbert_atlas [CharZero K] [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n)) (D : PresentationCode R n)
    (ok : Query.checkOrbit solve one valid orbit D = true)
    (interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q f c valid orbit D L)) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g := by
  refine hilbert_local_iso refs mapBase ?_
  intro L _ _ _
  obtain ⟨a⟩ := interp L
  letI := a.groupW
  letI := a.moduleW
  letI := a.groupV
  letI := a.moduleV
  exact hilbert_frame_check U p q f c one solve (correct L) valid orbit D ok
    a.encode a.inj a.image a.data a.rel (W := a.W) (V := a.V) a.embed a.frames
    a.change a.reflect a.forget a.complete a.evaluation

end Q473Plus.Effect.Payload
