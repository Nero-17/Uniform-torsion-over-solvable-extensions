import Mathlib
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Field E] (P : MvPolynomial F E)
  (stable : ∀ u : F, rename (fun x => u*x) P = P)

noncomputable def markingAwayLift97 (stable : ∀ u : F, rename (fun x => u*x) P = P) (u : F) :
    Localization.Away P →+* Localization.Away P :=
  IsLocalization.Away.lift P (S := Localization.Away P)
    (g := (algebraMap (MvPolynomial F E) (Localization.Away P)).comp
      (rename (fun x => u*x)).toRingHom) (by
        change IsUnit (algebraMap (MvPolynomial F E) (Localization.Away P)
          (rename (fun x => u*x) P))
        rw [stable u]
        exact IsLocalization.Away.algebraMap_isUnit P)

theorem marking_away_apply97 (u : F) (Q : MvPolynomial F E) :
    markingAwayLift97 P stable u (algebraMap _ (Localization.Away P) Q) =
    algebraMap _ (Localization.Away P) (rename (fun x => u*x) Q) := by
  unfold markingAwayLift97
  rw [IsLocalization.Away.lift_eq] <;> rfl

#print axioms marking_away_apply97
end Q473Plus.Lie.Grid.Model
