import Q473HilbertFrameTransitionCover
import HilbertConeReframe

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open Q473Plus.HilbertConeGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameConeTransition473 {X E S : Scheme.{0}} {u : E ⟶ X}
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
      hilbertPush (fun z => (D x hx).transitionAt (p x hx) (a x hx) (b x hx) z)
        (family (IsLocalRing.ResidueField (S.presheaf.stalk x))
          (fun y => (D x hx).liftedFrame (p x hx) (a x hx) (coords x hx y)) marks) =
      family (IsLocalRing.ResidueField (S.presheaf.stalk x))
        (fun y => (D x hx).liftedFrame (p x hx) (b x hx) (coords x hx y)) marks := by
  refine ⟨frameTransitionCover473 s t c unit D p a b
    (fun x hx => coords x hx point) first second, ?_⟩
  intro x hx
  let F := (D x hx).liftedFrame (p x hx) (a x hx)
  let G := (D x hx).liftedFrame (p x hx) (b x hx)
  have push := family_push (IsLocalRing.ResidueField (S.presheaf.stalk x))
    (fun y => F (coords x hx y)) marks (F.symm.trans G).toLinearMap
  simpa [F, G, transitionAt] using push

end Q473Plus.Effect.Payload.HilbertReal24Frames
