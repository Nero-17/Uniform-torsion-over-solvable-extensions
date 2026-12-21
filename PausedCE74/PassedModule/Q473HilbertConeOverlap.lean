import Q473HilbertConeTransition
import HilbertConeReframe

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open Q473Plus.HilbertConeGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameConeOverlap473 {X E S : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R : Type} {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)} {W : S.Opens}
    (s t c : Fin r → Γ(S,W)) (unit : (∑ j, c j * s j) = 1)
    (D : ∀ x : S, x ∈ W → HilbertReal24Frames u U
      (IsLocalRing.ResidueField (S.presheaf.stalk x)) R n r orbit)
    (p : ∀ (x : S) (_ : x ∈ W), Spec (.of
      (IsLocalRing.ResidueField (S.presheaf.stalk x))) ⟶ X)
    (a b : ∀ x (hx : x ∈ W), LiftAt (U := U) (p x hx))
    {A M : Type} [Add A] (marks : M → A) (point : A)
    (coords : ∀ x (hx : x ∈ W), A → (D x hx).V (pullback u (p x hx)))
    (first : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (s j)) =
        (D x hx).liftedFrame (p x hx) (a x hx) (coords x hx point) j)
    (second : ∀ x (hx : x ∈ W) j,
      IsLocalRing.residue _ (S.presheaf.germ W x hx (t j)) =
        (D x hx).liftedFrame (p x hx) (b x hx) (coords x hx point) j) :
    (⨆ j, S.basicOpen (t j)) = W ∧
    ∀ x (hx : x ∈ W),
      Query.holds (D x hx).c orbit (Sum.elim
        ((D x hx).read (a x hx).1 (a x hx).2.val)
        ((D x hx).read (b x hx).1 (b x hx).2.val)) ∧
      hilbertPush (fun z => (D x hx).transitionAt (p x hx) (a x hx) (b x hx) z)
        (family (IsLocalRing.ResidueField (S.presheaf.stalk x))
          (fun y => (D x hx).liftedFrame (p x hx) (a x hx) (coords x hx y)) marks) =
      family (IsLocalRing.ResidueField (S.presheaf.stalk x))
        (fun y => (D x hx).liftedFrame (p x hx) (b x hx) (coords x hx y)) marks := by
  obtain ⟨cover,cones⟩ := frameConeTransition473 s t c unit D p a b marks point coords first second
  refine ⟨cover, ?_⟩
  intro x hx
  refine ⟨?_, cones x hx⟩
  have h := ((D x hx).act (p x hx)).change
    ((D x hx).liftedFrame (p x hx) (a x hx))
    ((D x hx).transitionAt (p x hx) (a x hx) (b x hx))
  rw [(D x hx).transitionAt_read (p x hx) (a x hx) (b x hx)] at h
  have ha := ((D x hx).liftFrameExists (p x hx) (a x hx)).choose_spec
  rw [← ha]
  exact h

end Q473Plus.Effect.Payload.HilbertReal24Frames
