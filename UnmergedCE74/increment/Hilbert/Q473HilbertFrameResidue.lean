import Q473HilbertFrameOpens
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem frameResidue473 {S : Scheme.{0}} {W : S.Opens} (s : Γ(S,W))
    (x : S) (hx : x ∈ W) :
    x ∈ S.basicOpen s ↔
      IsLocalRing.residue _ (S.presheaf.germ W x hx s) ≠ 0 := by
  rw [S.mem_basicOpen s x hx, IsLocalRing.residue_ne_zero_iff_isUnit]

theorem frameResidueSearch473 {X E S : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R : Type} {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)}
    (x : S) {W : S.Opens} (hx : x ∈ W) (s : Fin r → Γ(S,W))
    {L : Type} [Field L] [DecidableEq L]
    (ι : IsLocalRing.ResidueField (S.presheaf.stalk x) →+* L)
    (D : HilbertReal24Frames u U L R n r orbit)
    (p : Spec (.of L) ⟶ X) (a : LiftAt (U := U) p) :
    let w := fun j => ι (IsLocalRing.residue _ (S.presheaf.germ W x hx (s j)))
    let v := (D.liftedFrame p a).symm w
    (∀ j, x ∈ S.basicOpen (s j) ↔ j ∈ D.frameCover473 p a v) ∧
      (x ∈ (⨆ j, S.basicOpen (s j)) ↔ v ≠ 0) := by
  intro w v
  have h : ∀ j, x ∈ S.basicOpen (s j) ↔ j ∈ D.frameCover473 p a v := by
    intro j
    rw [frameResidue473 (s j) x hx]
    simp [frameCover473, v, w, map_ne_zero_iff ι ι.injective]
  refine ⟨h, ?_⟩
  rw [TopologicalSpace.Opens.mem_iSup, ← D.frameCover473_spec p a v]
  exact exists_congr h

end Q473Plus.Effect.Payload.HilbertReal24Frames
