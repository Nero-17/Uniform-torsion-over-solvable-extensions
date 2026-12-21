import Legendre473ActualSumGlobal

noncomputable section
namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def sumOpenSource : Over (Spec (.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ sumPairOpen)))

def sumOpenChart (p : Chart false →ₐ[ℚ] sumPairOpen) : sumOpenSource ⟶ fieldTarget :=
  Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ legendreIn false) (by
    change (_ ≫ legendreIn false) ≫ legendreToBase =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ sumPairOpen))
    rw [Category.assoc, legendreIn_toBase, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact p.commutes)

variable {K : Type} [Field K] [Algebra ℚ K]

def sumOpenPoint (f : sumPairOpen →ₐ[ℚ] K) : fieldSource K ⟶ sumOpenSource :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ sumPairOpen)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact f.commutes)

theorem sumOpenPoint_chart (f : sumPairOpen →ₐ[ℚ] K)
    (p : Chart false →ₐ[ℚ] sumPairOpen) :
    sumOpenPoint f ≫ sumOpenChart p = fieldChart (f.comp p) := by
  ext1
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫ legendreIn false =
    Spec.map (CommRingCat.ofHom (f.comp p).toRingHom) ≫ legendreIn false
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

theorem actual_sum_restriction [CharZero K] (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (h : prod.lift (sumOpenChart left) (sumOpenChart right) ≫ plus =
      sumOpenChart sumPairEval) :
    let p := finiteEquiv K (f.comp left)
    let q := finiteEquiv K (f.comp right)
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some p) + pointEquiv K (some q))) :=
  actual_sum_global f plus (sumOpenPoint f) (sumOpenChart left)
    (sumOpenChart right) (sumOpenChart sumPairEval)
    (sumOpenPoint_chart f left) (sumOpenPoint_chart f right)
    (sumOpenPoint_chart f sumPairEval) h

end Q473.Legendre473.SumOverlap
