import HilbertReal24SemanticFrames

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

namespace HilbertReal24Frames

variable {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {L R : Type} [Field L] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit)
    (p : Spec (.of L) ⟶ X)

abbrev LiftAt := Σ i : U.I₀, {x : Spec (.of L) ⟶ U.X i // x ≫ U.f i = p}

theorem liftFrameExists (a : LiftAt (U := U) p) :
    ∃ b : D.V (pullback u p) ≃ₗ[L] (Fin r → L),
      D.encode _ (pullback.fst u p) (pullback.snd u p) b = D.read a.1 a.2.val := by
  rcases a with ⟨i,x,h⟩
  change x ≫ U.f i = p at h
  subst p
  obtain ⟨e,h₁,h₂⟩ := FineHilbertRepresentation.universalPull u (U.f i) x _ rfl
  refine ⟨(D.sections e).trans (D.frame i x), ?_⟩
  rw [D.invariant, h₁, h₂]
  rfl

noncomputable def liftedFrame (a : LiftAt (U := U) p) :=
  (D.liftFrameExists p a).choose

noncomputable def transitionAt (a b : LiftAt (U := U) p) :=
  (D.liftedFrame p a).symm.trans (D.liftedFrame p b)

theorem transitionAt_read (a b : LiftAt (U := U) p) :
    D.encode _ (pullback.fst u p) (pullback.snd u p)
      ((D.liftedFrame p a).trans (D.transitionAt p a b)) = D.read b.1 b.2.val := by
  have h : (D.liftedFrame p a).trans (D.transitionAt p a b) = D.liftedFrame p b := by
    ext v j
    simp [transitionAt]
  rw [h]
  exact (D.liftFrameExists p b).choose_spec

theorem transitionAt_triple (a b c : LiftAt (U := U) p) :
    (D.transitionAt p a b).trans (D.transitionAt p b c) = D.transitionAt p a c := by
  ext v j
  simp [transitionAt]

end HilbertReal24Frames
end Q473Plus.Effect.Payload
