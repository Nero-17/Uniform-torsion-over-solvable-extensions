import Legendre473DecodedPairLocal
import Legendre473ActualSumRestriction

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem decoded_sum_open_eval (a : fieldSource K ⟶ sumOpenSource)
    (x : fieldSource K ⟶ fieldTarget ⨯ fieldTarget)
    (ha : a ≫ prod.lift (sumOpenChart left) (sumOpenChart right) = x) :
    decodedValue473 (a ≫ sumOpenChart sumPairEval) =
      decodedValue473 (x ≫ prod.fst) + decodedValue473 (x ≫ prod.snd) := by
  have h : ∃ g : sumPairOpen →ₐ[ℚ] K, a = sumOpenPoint g := by
    let u : Spec (.of K) ⟶ Spec (.of sumPairOpen) := a.left
    obtain ⟨r, hr⟩ := Spec.map_surjective u
    have hc : r.hom.comp (algebraMap ℚ sumPairOpen) = algebraMap ℚ K :=
      Subsingleton.elim _ _
    let g : sumPairOpen →ₐ[ℚ] K :=
      { r.hom with commutes' := fun t => DFunLike.congr_fun hc t }
    refine ⟨g, ?_⟩
    apply Over.OverMorphism.ext
    exact hr.symm
  obtain ⟨g, rfl⟩ := h
  subst x
  rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_snd,
    sumOpenPoint_chart, sumOpenPoint_chart, sumOpenPoint_chart]
  exact decoded_sum_local_value g

end Q473.Legendre473.SumOverlap
