import Q473HilbertFrameRebaseOpen

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameTransitionCover473 {X E S : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R : Type} {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)} {W : S.Opens}
    (s t c : Fin r → Γ(S,W)) (unit : (∑ j, c j * s j) = 1)
    (D : ∀ x : S, x ∈ W → HilbertReal24Frames u U
      (IsLocalRing.ResidueField (S.presheaf.stalk x)) R n r orbit)
    (p : ∀ (x : S) (_ : x ∈ W), Spec (.of
      (IsLocalRing.ResidueField (S.presheaf.stalk x))) ⟶ X)
    (a b : ∀ x (hx : x ∈ W), LiftAt (U := U) (p x hx))
    (v : ∀ x (hx : x ∈ W), (D x hx).V (pullback u (p x hx)))
    (first : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (s j)) =
        (D x hx).liftedFrame (p x hx) (a x hx) (v x hx) j)
    (second : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (t j)) =
        (D x hx).liftedFrame (p x hx) (b x hx) (v x hx) j) :
    (⨆ j, S.basicOpen (t j)) = W := by
  have same := frameOpenRebase473 s t
    (fun x hx => (D x hx).transitionAt (p x hx) (a x hx) (b x hx))
    (by
      intro x hx
      change (D x hx).transitionAt (p x hx) (a x hx) (b x hx)
        (fun j => IsLocalRing.residue _ (S.presheaf.germ W x hx (s j))) =
          (fun j => IsLocalRing.residue _ (S.presheaf.germ W x hx (t j)))
      rw [funext (first x hx), funext (second x hx)]
      simp [transitionAt])
  exact same.symm.trans (frameBezoutCover473 s c unit)

end Q473Plus.Effect.Payload.HilbertReal24Frames
