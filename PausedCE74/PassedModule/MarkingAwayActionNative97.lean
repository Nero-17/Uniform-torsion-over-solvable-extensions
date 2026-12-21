import MarkingAwayLiftNative97
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Field E] (P : MvPolynomial F E)
  (stable : ∀ u : F, rename (fun x => u*x) P = P)

theorem marking_away_one97 :
    markingAwayLift97 P stable 1 = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (M := .powers P)
  apply RingHom.ext
  intro Q
  change markingAwayLift97 P stable 1 (algebraMap _ (Localization.Away P) Q) =
    algebraMap _ (Localization.Away P) Q
  rw [marking_away_apply97]
  have h : rename (R := E) (fun x : F => 1*x) = AlgHom.id E (MvPolynomial F E) := by
    ext i
    simp
  rw [h]
  rfl

theorem marking_away_mul97 (u t : F) :
    markingAwayLift97 P stable (u*t) =
    (markingAwayLift97 P stable u).comp (markingAwayLift97 P stable t) := by
  apply IsLocalization.ringHom_ext (M := .powers P)
  apply RingHom.ext
  intro Q
  simp only [RingHom.comp_apply,marking_away_apply97]
  have h : rename (R := E) (fun x => u*t*x) =
      (rename (fun x => u*x)).comp (rename (fun x => t*x)) := by
    ext i
    simp [mul_assoc]
  rw [h]
  rfl

noncomputable def markingAwayAction97
    (stable : ∀ u : F, rename (fun x => u*x) P = P) :
    F →* (Localization.Away P ≃+* Localization.Away P) where
  toFun u :=
    { toFun := markingAwayLift97 P stable u
      invFun := markingAwayLift97 P stable u⁻¹
      left_inv := by
        intro x
        change ((markingAwayLift97 P stable u⁻¹).comp (markingAwayLift97 P stable u)) x = x
        rw [← marking_away_mul97,inv_mul_cancel,marking_away_one97]
        rfl
      right_inv := by
        intro x
        change ((markingAwayLift97 P stable u).comp (markingAwayLift97 P stable u⁻¹)) x = x
        rw [← marking_away_mul97,mul_inv_cancel,marking_away_one97]
        rfl
      map_mul' := map_mul (markingAwayLift97 P stable u)
      map_add' := map_add (markingAwayLift97 P stable u) }
  map_one' := by
    apply RingEquiv.ext
    intro x
    exact DFunLike.congr_fun (marking_away_one97 P stable) x
  map_mul' u t := by
    apply RingEquiv.ext
    intro x
    exact DFunLike.congr_fun (marking_away_mul97 P stable u t) x

#print axioms markingAwayAction97
end Q473Plus.Lie.Grid.Model
