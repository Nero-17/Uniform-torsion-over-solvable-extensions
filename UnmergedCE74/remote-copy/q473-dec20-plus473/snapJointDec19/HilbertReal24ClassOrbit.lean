import HilbertReal24FrameGlue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}

/-- Classification is only on valid codes. Equality of two codes, even in
different frames, recovers the underlying marked geometric point. -/
structure HilbertReal24ClassOrbit {F : Type} [Field F]
    (D : HilbertReal24Frames u U F R n r orbit) (f : ∀ i, U.X i ⟶ Y)
    (valid : Query R (Fin n)) where
  point : {z : Fin n → F // Query.holds D.c valid z} → (Spec (.of F) ⟶ Y)
  V : (Spec (.of F) ⟶ Y) → Type
  [add : ∀ y, AddCommGroup (V y)]
  [modF : ∀ y, Module F (V y)]
  embed : ∀ y, (V y ≃ₗ[F] (Fin r → F)) → Fin n → F
  act : ∀ y, HilbertFrameAction D.c orbit (embed y)
  frame : ∀ z, V (point z) ≃ₗ[F] (Fin r → F)
  roundtrip : ∀ z, embed (point z) (frame z) = z.val
  forget : ∀ y y' a b, embed y a = embed y' b → y = y'
  legal : ∀ i x, Query.holds D.c valid (D.read i x)
  localClass : ∀ i x, point ⟨D.read i x, legal i x⟩ = x ≫ f i

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem HilbertReal24ClassOrbit.reflectPoint {F : Type} [Field F]
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)
    (z w : {z : Fin n → F // Query.holds D.c valid z})
    (h : Query.holds D.c orbit (Sum.elim z.val w.val)) : C.point z = C.point w := by
  have hz : Query.holds D.c orbit (Sum.elim (C.embed (C.point z) (C.frame z)) w.val) := by
    rw [C.roundtrip]
    exact h
  obtain ⟨b,hb⟩ := (C.act (C.point z)).reflect (C.frame z) w.val hz
  exact C.forget _ _ _ _ (hb.trans (C.roundtrip w).symm)

theorem hilbert_real24_class_orbit_glue {K : Type} [Field K]
    [IsReduced X] (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p := by
  refine hilbert_real24_frame_glue p q f mapBase data ?_
  intro F _ _ i j x y h
  let C := classes F
  exact (C.localClass i x).symm.trans
    ((C.reflectPoint ⟨_, C.legal i x⟩ ⟨_, C.legal j y⟩ h).trans (C.localClass j y))

end Q473Plus.Effect.Payload
