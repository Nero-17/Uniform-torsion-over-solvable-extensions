import HilbertUniversalFrames

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem atlasOverlap473 {X E : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R L : Type} [Field L] {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit)
    (i j : U.I₀) (z : Spec (.of L) ⟶ pullback (U.f i) (U.f j)) :
    Query.holds D.c orbit (Sum.elim
      (D.read i (z ≫ pullback.fst (U.f i) (U.f j)))
      (D.read j (z ≫ pullback.snd (U.f i) (U.f j)))) := by
  let p := (z ≫ pullback.fst (U.f i) (U.f j)) ≫ U.f i
  let a : LiftAt (U := U) p := ⟨i, z ≫ pullback.fst _ _, rfl⟩
  let b : LiftAt (U := U) p := ⟨j, z ≫ pullback.snd _ _, by
    unfold p
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  have h := (D.act p).change (D.liftedFrame p a) (D.transitionAt p a b)
  rw [D.transitionAt_read p a b] at h
  have e : D.encode _ (pullback.fst u p) (pullback.snd u p)
      (D.liftedFrame p a) = D.read a.1 a.2.val :=
    (D.liftFrameExists p a).choose_spec
  rw [e] at h
  exact h

end Q473Plus.Effect.Payload.HilbertReal24Frames
