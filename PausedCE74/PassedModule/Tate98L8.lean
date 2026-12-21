import Tate94J8
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Variety Q473.DepthBridge Q473.Fields Effect.RankTables
variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
  (A : AbelianVariety K) (P : PullbackModel A (base77 E))
  (w : A.Points → A.Points → ZMod 3) (χ : Gal K → (ZMod 3)ˣ)
  (hw : ∀ (g : Gal K) (x y : A.Points), (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 →
    w (g • x) (g • y) = (χ g).val * w x y)
  {V : Type} [AddCommGroup V] (m : V ≃+ ↥(division P.variety.Points 3))

include hw in
theorem geoPair98L8 (s : Gal E) (x y : V) :
    w (points77 E A P (m (geo7Perm P.variety m s x)).val)
      (points77 E A P (m (geo7Perm P.variety m s y)).val) =
    (χ (restriction26 E s).val).val *
      w (points77 E A P (m x).val) (points77 E A P (m y).val) := by
  rw [geo7_apply, geo7_apply]
  exact pairRestrict94J8 E A P w χ hw s (m x) (m y)

include hw in
theorem geoFrame98L8 {N : Type} [DecidableEq N] [Module (ZMod 3) V]
    (f : (N → ZMod 3) ≃ₗ[ZMod 3] V) (s : Gal E) (x y : N → ZMod 3) :
    framePair84G8 (fun a b => w (points77 E A P (m a).val)
      (points77 E A P (m b).val)) f
      (f.symm (geo7Perm P.variety m s (f x)))
      (f.symm (geo7Perm P.variety m s (f y))) =
    (χ (restriction26 E s).val).val *
      framePair84G8 (fun a b => w (points77 E A P (m a).val)
        (points77 E A P (m b).val)) f x y := by
  unfold framePair84G8
  rw [f.apply_symm_apply, f.apply_symm_apply]
  exact geoPair98L8 E A P w χ hw m s (f x) (f y)

end Q473Plus
