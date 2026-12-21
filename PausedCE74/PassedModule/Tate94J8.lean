import TateGeo88
import Tate84G8

namespace Q473Plus
open Q473.Main Q473.Variety Q473.DepthBridge Q473.Fields
variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
  (A : AbelianVariety K) (P : PullbackModel A (base77 E))
  (w : A.Points → A.Points → ZMod 3) (χ : Gal K → (ZMod 3)ˣ)
  (hw : ∀ (g : Gal K) (x y : A.Points), (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 →
    w (g • x) (g • y) = (χ g).val * w x y)

include hw in
theorem pairRestrict94J8 (s : Gal E) (x y : division P.variety.Points 3) :
    w (points77 E A P (s • x.val)) (points77 E A P (s • y.val)) =
      (χ (restriction26 E s).val).val *
        w (division88 E A P x).val (division88 E A P y).val := by
  rw [points77_action, points77_action]
  exact hw (restriction26 E s).val _ _ (division88 E A P x).property
    (division88 E A P y).property

variable {V N : Type} [AddCommGroup V] [Module (ZMod 3) V] [DecidableEq N]
  (point : V → division P.variety.Points 3)
  (f : (N → ZMod 3) ≃ₗ[ZMod 3] V) (s : Gal E) (σ : V ≃ₗ[ZMod 3] V)
  (hσ : ∀ x, (point (σ x)).val = s • (point x).val)

include hw hσ in
theorem frameRestrict94J8 (x y : N → ZMod 3) :
    framePair84G8 (fun a b => w (points77 E A P (point a).val)
      (points77 E A P (point b).val)) f
      (((f.trans σ).trans f.symm) x) (((f.trans σ).trans f.symm) y) =
    (χ (restriction26 E s).val).val *
      framePair84G8 (fun a b => w (points77 E A P (point a).val)
        (points77 E A P (point b).val)) f x y := by
  refine frameTwist84G8 _ f σ (χ (restriction26 E s).val) ?_ x y
  intro a b
  rw [hσ a, hσ b]
  exact pairRestrict94J8 E A P w χ hw s (point a) (point b)

end Q473Plus
