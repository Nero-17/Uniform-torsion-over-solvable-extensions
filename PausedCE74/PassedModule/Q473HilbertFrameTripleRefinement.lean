import Q473HilbertFrameTransitionCover

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameTripleRefinement473 {X E S : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R : Type} {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)} {W : S.Opens}
    (s t z c : Fin r → Γ(S,W)) (unit : (∑ j, c j * s j) = 1)
    (D : ∀ x : S, x ∈ W → HilbertReal24Frames u U
      (IsLocalRing.ResidueField (S.presheaf.stalk x)) R n r orbit)
    (p : ∀ (x : S) (_ : x ∈ W), Spec (.of
      (IsLocalRing.ResidueField (S.presheaf.stalk x))) ⟶ X)
    (a b d : ∀ x (hx : x ∈ W), LiftAt (U := U) (p x hx))
    (v : ∀ x (hx : x ∈ W), (D x hx).V (pullback u (p x hx)))
    (first : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (s j)) =
        (D x hx).liftedFrame (p x hx) (a x hx) (v x hx) j)
    (second : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (t j)) =
        (D x hx).liftedFrame (p x hx) (b x hx) (v x hx) j)
    (third : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (z j)) =
        (D x hx).liftedFrame (p x hx) (d x hx) (v x hx) j) :
    ∀ x : S, x ∈ W ↔ ∃ i j k, x ∈ S.basicOpen (s i) ∧
      x ∈ S.basicOpen (t j) ∧ x ∈ S.basicOpen (z k) := by
  have ht := frameTransitionCover473 s t c unit D p a b v first second
  have hz := frameTransitionCover473 s z c unit D p a d v first third
  have hs := frameBezoutCover473 s c unit
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ (⨆ j, S.basicOpen (s j)) by rw [hs]; exact hx)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ (⨆ j, S.basicOpen (t j)) by rw [ht]; exact hx)
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ (⨆ j, S.basicOpen (z j)) by rw [hz]; exact hx)
    exact ⟨i, j, k, hi, hj, hk⟩
  · rintro ⟨i, j, k, hi, hj, hk⟩
    exact S.basicOpen_le (s i) hi
end Q473Plus.Effect.Payload.HilbertReal24Frames
