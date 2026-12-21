import Q473HilbertOrbitFrames
import Q473HilbertFrameCover
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem hilbert_classification_from_universal_lifts
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid)
    (frames : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Spec (.of F) ⟶ Y),
      ∃ b, Query.holds (data F).c valid ((classes F).embed y b))
    (source : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (fun i => U.f i) valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  refine hilbert_classification_from_frame_changes p q f mapBase data valid classes frames ?_ source
  intro F _ _ z
  let C := source F
  obtain ⟨i, x, hx⟩ := hilbert_lift_field_point U (C.point z)
  have eq : C.point z = C.point ⟨_, C.legal i x⟩ :=
    hx.symm.trans (C.localClass i x).symm
  have ht := (C.orbit_iff_point1224 z ⟨_, C.legal i x⟩).mpr eq
  have ht' : Query.holds (data F).c orbit
      (Sum.elim ((classes F).embed ((classes F).point z) ((classes F).frame z))
        ((data F).read i x)) := by
    rw [(classes F).roundtrip z]
    exact ht
  obtain ⟨A, hA⟩ := ((classes F).act ((classes F).point z)).reflect
    ((classes F).frame z) ((data F).read i x) ht'
  exact ⟨i, x, A, hA⟩

namespace HilbertReal24Frames
open CategoryTheory.Limits
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem transitionAt_read_on_cover {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {L R : Type} [Field L] [DecidableEq L] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit) (p : Spec (.of L) ⟶ X)
    (a b : LiftAt (U := U) p) (v : D.V (pullback u p)) (hv : v ≠ 0) :
    D.encode _ (pullback.fst u p) (pullback.snd u p)
      ((D.liftedFrame p a).trans (D.transitionAt p a b)) = D.read b.1 b.2.val ∧
    ∃ j ∈ D.frameCover473 p b v,
      let w := D.transitionAt p a b (D.liftedFrame p a v)
      (w j)⁻¹ * w j = 1 :=
  ⟨D.transitionAt_read p a b, D.frameCover473_rebase p a b v hv⟩

end HilbertReal24Frames
#print axioms hilbert_classification_from_universal_lifts
end Q473Plus.Effect.Payload
