import Q473Plus.Effect.FixedCanonical
import Q473Plus.Effect.SmoothTransitions
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module exteriorPower
noncomputable section
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {n : ℕ}

theorem alternating_frame_change (b c : Basis (Fin n) R P)
    (l : AlternatingMap R P Q (Fin n)) :
    l c = b.det c • l b := by
  have eq := congrArg (alternatingMapLinearEquiv l) (wedgeFrame_change b c)
  simpa only [map_smul,alternatingMapLinearEquiv_apply_ιMulti] using eq

variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} {M L : X.Modules}

theorem alternating_frame_rule (a : Transitions U) (w : AlternatingSections M L n)
    (f : ∀ i, SheafOfModules.over L (U i) ≅ SheafOfModules.unit _)
    (s : ∀ i, Fin n → Γ(M,U i))
    (frame : ∀ i, frameOfIso L (U i) (f i) = w.value (U i) (s i))
    (i j : J) {T : Type} [AddCommGroup T] [Module Γ(X,U i ⊓ U j) T]
    (b c : Basis (Fin n) Γ(X,U i ⊓ U j) T)
    (m : T →ₗ[Γ(X,U i ⊓ U j)] Γ(M,U i ⊓ U j))
    (left : ∀ k, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i k) = m (c k))
    (right : ∀ k, M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j k) = m (b k))
    (det : a.val i j = b.det c) :
    L.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (frameOfIso L (U i) (f i)) =
      a.val i j • L.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
        (frameOfIso L (U j) (f j)) := by
  rw [frame, frame, w.restrict, w.restrict, det, funext left, funext right]
  exact alternating_frame_change b c ((w.value _).compLinearMap m)
end
end Q473Plus.Effect.Payload
