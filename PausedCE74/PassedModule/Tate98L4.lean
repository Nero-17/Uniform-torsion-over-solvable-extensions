import Tate94K4
import Tate94J8

namespace Q473Plus
open Q473.Main Q473.Variety Q473.DepthBridge Q473.Fields

variable {K : Type} [Field K] [NumberField K]
  (E : IntermediateField K (AlgebraicClosure K))
  (A : AbelianVariety K) (P : PullbackModel A (base77 E))
  (w : A.Points → A.Points → ZMod 3) (χ : Gal K → (ZMod 3)ˣ)
  (hw : ∀ (g : Gal K) (x y : A.Points), (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 →
    w (g • x) (g • y) = (χ g).val * w x y)
  (e h : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  (s : Gal E)

include hw in
theorem identify98L4 (x y : division P.variety.Points 3)
    (hn : w (division88 E A P x).val (division88 E A P y).val ≠ 0)
    (cov : e (w (points77 E A P (s • x.val)) (points77 E A P (s • y.val))) =
      rootAction76E4 (restriction26 E s).val
        (e (w (division88 E A P x).val (division88 E A P y).val))) :
    (χ (restriction26 E s).val).val =
      h.symm (rootAction76E4 (restriction26 E s).val (h 1)) := by
  rw [← sameMultiplier94K4 e h (restriction26 E s).val]
  apply mul_right_cancel₀ hn
  rw [← pairRestrict94J8 E A P w χ hw s x y]
  have hc := congrArg e.symm cov
  rw [e.symm_apply_apply] at hc
  rw [hc, root_equiv81 e (rootAction76E4 (restriction26 E s).val)
    (e.symm (rootAction76E4 (restriction26 E s).val (e 1))) (e.apply_symm_apply _).symm, e.symm_apply_apply]

variable {V N : Type} [AddCommGroup V] [Module (ZMod 3) V] [DecidableEq N]
  (point : V → division P.variety.Points 3)
  (f g : (N → ZMod 3) ≃ₗ[ZMod 3] V) (σ : V ≃ₗ[ZMod 3] V)
  (hσ : ∀ x, (point (σ x)).val = s • (point x).val)

include hw hσ in
theorem frames98L4
    (hc : (χ (restriction26 E s).val).val =
      h.symm (rootAction76E4 (restriction26 E s).val (h 1)))
    (x y : N → ZMod 3) :
    (f.trans g.symm) (((f.trans σ).trans f.symm) x) =
      ((g.trans σ).trans g.symm) ((f.trans g.symm) x) ∧
    framePair84G8 (fun a b => w (points77 E A P (point a).val)
      (points77 E A P (point b).val)) g
        ((f.trans g.symm) (((f.trans σ).trans f.symm) x))
        ((f.trans g.symm) (((f.trans σ).trans f.symm) y)) =
      h.symm (rootAction76E4 (restriction26 E s).val (h 1)) *
        framePair84G8 (fun a b => w (points77 E A P (point a).val)
          (points77 E A P (point b).val)) f x y := by
  constructor
  · simp
  · rw [← hc]
    simpa [framePair84G8] using frameRestrict94J8 E A P w χ hw point f s σ hσ x y

end Q473Plus
