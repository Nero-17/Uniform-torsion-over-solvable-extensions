import HilbertAtlasCode

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_interp_coordinates {K L R : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} {n : ℕ} (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    (c : R → K) (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (D : PresentationCode R n)
    (data : hilbertChartPoints U p L → Fin n → L)
    (localCode : hilbertChartPoints U p L → Fin D.1 → L)
    (overlap : ∀ a b, localCode a = localCode b ↔ a.2.val ≫ U.f a.1 = b.2.val ≫ U.f b.1)
    (cover : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ a, localCode a = x)
    (graph : ∀ a, Joint.relation D.2.2.2 c (data a) (localCode a))
    (W : Type) [AddCommGroup W] [Module L W]
    (V : markedPoints q L → Type) [∀ y, AddCommGroup (V y)] [∀ y, Module L (V y)]
    (embed : ∀ y, (V y ≃ₗ[L] W) → Fin n → L)
    (frames : ∀ y, Nonempty (V y ≃ₗ[L] W))
    (change : ∀ y a (b : W ≃ₗ[L] W),
      Query.holds c orbit (Sum.elim (embed y a) (embed y (a.trans b))))
    (reflect : ∀ y a z, Query.holds c orbit (Sum.elim (embed y a) z) →
      ∃ b : W ≃ₗ[L] W, embed y (a.trans b) = z)
    (forget : ∀ y z a b, embed y a = embed z b → y = z)
    (complete : ∀ z : Fin n → L, Query.holds c valid z ↔ ∃ y a, embed y a = z)
    (evaluation : ∀ a : hilbertChartPoints U p L,
      ∃ (y : markedPoints q L) (b : V y ≃ₗ[L] W), embed y b = data a ∧ a.2.val ≫ f a.1 = y.val) :
    Nonempty (HilbertChartInterpretation U p q f c valid orbit D L) := by
  obtain ⟨encode,inj,image,rel⟩ :=
    hilbert_atlas_code U p D c data localCode overlap cover graph
  exact ⟨{ encode := encode, inj := inj, image := image, data := data, rel := rel,
           W := W, V := V, embed := embed, frames := frames, change := change,
           reflect := reflect, forget := forget, complete := complete, evaluation := evaluation }⟩

end Q473Plus.Effect.Payload
