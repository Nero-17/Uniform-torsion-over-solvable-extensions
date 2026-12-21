import Legendre473AddScheme
import Legendre473BaseEval
import Legendre473BaseEquiv
import Legendre473AddPair

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def signChart (b : Bool) : Chart b →ₐ[ℚ] Chart b :=
  chartEval b (x b) (-y b) (by
    have h := chart_equation b
    cases b <;> simp [equation, map_ofNat, x, y] at h ⊢ <;> linear_combination h)

@[simp] theorem signChart_x (b : Bool) : signChart b (x b) = x b :=
  chartEval_x _ _ _ _
@[simp] theorem signChart_y (b : Bool) : signChart b (y b) = -y b :=
  chartEval_y _ _ _ _

def signSpec (b : Bool) : Spec (.of (Chart b)) ⟶ Spec (.of (Chart b)) :=
  Spec.map (CommRingCat.ofHom (signChart b).toRingHom)

theorem signSpec_sq (b : Bool) : signSpec b ≫ signSpec b = 𝟙 _ := by
  have h : (signChart b).comp (signChart b) = AlgHom.id ℚ (Chart b) := by
    apply chart_ext <;> simp
  rw [signSpec, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun z => DFunLike.congr_fun h z

set_option maxHeartbeats 2400000 in
theorem signSpec_glue :
    glueLeft ≫ signSpec false ≫ legendreInl =
      glueRight ≫ signSpec true ≫ legendreInr := by
  let f := (IsScalarTower.toAlgHom ℚ (Chart false) (Overlap false)).comp (signChart false)
  let g := (chartTransition false).comp (signChart true)
  have hx : f (x false) * g (x true) = 1 := by
    dsimp only [f, g, AlgHom.comp_apply]
    rw [signChart_x false]
    change ox false * chartTransition false (signChart (!false) (x (!false))) = 1
    rw [signChart_x (!false)]
    change ox false * chartTransition false (x (!false)) = 1
    rw [chartTransition_X, ox_invX]
  have hy : g (y true) = f (y false) * g (x true) ^ 2 := by
    dsimp only [f, g, AlgHom.comp_apply]
    change chartTransition false (signChart true (y true)) =
      algebraMap (Chart false) (Overlap false) (signChart false (y false)) *
        chartTransition false (signChart true (x true)) ^ 2
    rw [signChart_y false, _root_.map_neg (algebraMap (Chart false) (Overlap false)) (y false)]
    change chartTransition false (signChart (!false) (y (!false))) =
      -oy false * chartTransition false (signChart (!false) (x (!false))) ^ 2
    rw [signChart_y (!false), signChart_x (!false), _root_.map_neg (chartTransition false) (y (!false))]
    change -(chartTransition false (y (!false))) =
      -oy false * chartTransition false (x (!false)) ^ 2
    rw [chartTransition_Y, chartTransition_X, neg_mul]
  have hr : glueRight ≫ signSpec true = Spec.map (CommRingCat.ofHom g.toRingHom) := by
    rw [glueRight, signSpec, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change overlapMap false (algebraMap (Chart true) (Overlap true) (signChart true z)) =
      chartTransition false (signChart true z)
    have lifted (b : Bool) (w : Chart (!b)) :
        overlapMap b (algebraMap (Chart (!b)) (Overlap (!b)) w) = chartTransition b w := by
      rw [overlapMap, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl
    exact lifted false (signChart true z)
  rw [← Category.assoc, ← Category.assoc, hr, glueLeft, signSpec, ← Spec.map_comp]
  exact chart_overlap_morphism f g (factor_chart_overlap f g hx hy)

def signScheme : legendreScheme ⟶ legendreScheme :=
  pushout.desc _ _ signSpec_glue

@[reassoc] theorem signScheme_chart (b : Bool) :
    legendreIn b ≫ signScheme = signSpec b ≫ legendreIn b := by
  cases b
  · exact pushout.inl_desc _ _ signSpec_glue
  · exact pushout.inr_desc _ _ signSpec_glue

theorem signScheme_sq : signScheme ≫ signScheme = 𝟙 _ := by
  apply pushout.hom_ext
  · change legendreIn false ≫ signScheme ≫ signScheme = legendreIn false ≫ 𝟙 _
    rw [signScheme_chart_assoc, signScheme_chart, ← Category.assoc, signSpec_sq,
      Category.id_comp, Category.comp_id]
  · change legendreIn true ≫ signScheme ≫ signScheme = legendreIn true ≫ 𝟙 _
    rw [signScheme_chart_assoc, signScheme_chart, ← Category.assoc, signSpec_sq,
      Category.id_comp, Category.comp_id]

theorem signScheme_base : signScheme ≫ legendreToBase = legendreToBase := by
  have h (b : Bool) : legendreIn b ≫ signScheme ≫ legendreToBase =
      legendreIn b ≫ legendreToBase := by
    rw [signScheme_chart_assoc, legendreIn_toBase, signSpec, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun q => (signChart b).commutes q
  apply pushout.hom_ext
  · exact h false
  · exact h true

def signOver : fieldTarget ⟶ fieldTarget := Over.homMk signScheme signScheme_base

theorem signOver_sq : signOver ≫ signOver = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact signScheme_sq

theorem sign_pair_involutive (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (origin : ⊤_ (Over (Spec (.of ℚ))) ⟶ fieldTarget)
    {T : Over (Spec (.of ℚ))} (p : T ⟶ fieldTarget) :
    (pairOperations plus signOver origin).neg
      ((pairOperations plus signOver origin).neg p) = p := by
  change (p ≫ signOver) ≫ signOver = p
  rw [Category.assoc, signOver_sq, Category.comp_id]

end Q473.Legendre473




