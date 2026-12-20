import HilbertReal24ClassOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {F : Type} [Field F]
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)
    (z w : {z : Fin n → F // Query.holds D.c valid z})

theorem HilbertReal24ClassOrbit.orbit_of_point (h : C.point z = C.point w) :
    Query.holds D.c orbit (Sum.elim z.val w.val) := by
  have hw : ∃ b, C.embed (C.point z) b = w.val := by
    rw [h]
    exact ⟨C.frame w, C.roundtrip w⟩
  obtain ⟨b, hb⟩ := hw
  have horbit := (C.act (C.point z)).action.1 (C.frame z) b
  rw [C.roundtrip, hb] at horbit
  exact horbit

theorem HilbertReal24ClassOrbit.orbit_iff_point :
    Query.holds D.c orbit (Sum.elim z.val w.val) ↔ C.point z = C.point w :=
  ⟨C.reflectPoint z w, C.orbit_of_point z w⟩

end Q473Plus.Effect.Payload
