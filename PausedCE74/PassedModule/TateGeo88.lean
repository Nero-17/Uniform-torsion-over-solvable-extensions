import TateGeo77

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Variety Q473.DepthBridge Q473.Fields Matrix
variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
  {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (ρ : Gal K →* Matrix.GeneralLinearGroup I (ZMod p))

def restricted88 : Gal E →* Matrix.GeneralLinearGroup I (ZMod p) :=
  ρ.comp (E.fixingSubgroup.subtype.comp (restriction26 E))

theorem restricted88_mul (s t : Gal E) :
    restricted88 E ρ (s*t) = restricted88 E ρ s * restricted88 E ρ t :=
  map_mul (restricted88 E ρ) s t

variable (A : AbelianVariety K) (P : PullbackModel A (base77 E))

def division88 (x : division P.variety.Points p) : division A.Points p :=
  ⟨points77 E A P x.val, by
    change p • points77 E A P x.val = 0
    rw [← map_nsmul, show p • x.val = 0 from x.property, map_zero]⟩

theorem restricted88_point (coord : A.Points → I → ZMod p)
    (hc : ∀ (s : Gal K) (x : A.Points), p • x = 0 →
      coord (s • x) = (ρ s).val.mulVec (coord x))
    (s : Gal E) (x : division P.variety.Points p) :
    coord (points77 E A P (s • x.val)) =
      (restricted88 E ρ s).val.mulVec (coord (division88 E A P x).val) := by
  rw [points77_action]
  exact hc (restriction26 E s).val (points77 E A P x.val) (division88 E A P x).property

end Q473Plus

