import MarkingRestrictNative99
import MarkingAwayActionNative97
import MarkingInvariantSpecNative95
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Field E] {P Q : MvPolynomial F E}
  (s : ∀ u : F, rename (fun x => u*x) P = P)
  (t : ∀ u : F, rename (fun x => u*x) Q = Q)
  (h : P ∣ Q)

theorem marking_restrict_action99 (u : F) :
    (markingRestrict99 h).comp (markingAwayLift97 P s u) =
      (markingAwayLift97 Q t u).comp (markingRestrict99 h) := by
  apply IsLocalization.ringHom_ext (M := .powers P)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,marking_restrict_apply99,marking_away_apply97]

noncomputable def markingInvariantRestrict99 (h : P ∣ Q) :
    ↥(markingInvariant95 (markingAwayAction97 P s)) →+*
      ↥(markingInvariant95 (markingAwayAction97 Q t)) where
  toFun f := ⟨fun x => markingRestrict99 h (f.val x), by
    intro x u
    change markingRestrict99 h (f.val (x*u)) =
      markingAwayLift97 Q t u⁻¹ (markingRestrict99 h (f.val x))
    rw [f.property x u]
    exact DFunLike.congr_fun (marking_restrict_action99 s t h u⁻¹) (f.val x)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (markingRestrict99 h))
  map_one' := Subtype.ext (funext fun _ => map_one (markingRestrict99 h))
  map_add' f g := Subtype.ext (funext fun x => map_add (markingRestrict99 h) (f.val x) (g.val x))
  map_mul' f g := Subtype.ext (funext fun x => map_mul (markingRestrict99 h) (f.val x) (g.val x))

#print axioms markingInvariantRestrict99
end Q473Plus.Lie.Grid.Model
