import Legendre473SumOpenRestriction

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

noncomputable section

def sumOpenInclusion (V : (fieldTarget ⨯ fieldTarget).left.Opens) :
    Over.mk (V.ι ≫ (fieldTarget ⨯ fieldTarget).hom) ⟶ fieldTarget ⨯ fieldTarget :=
  Over.homMk V.ι rfl

theorem sum_open_projection_base (V : (fieldTarget ⨯ fieldTarget).left.Opens)
    (π : fieldTarget ⨯ fieldTarget ⟶ fieldTarget) :
    (V.ι ≫ π.left) ≫ fieldTarget.hom = V.ι ≫ (fieldTarget ⨯ fieldTarget).hom := by
  rw [Category.assoc, Over.w π]

def sumOpenProjection (V : (fieldTarget ⨯ fieldTarget).left.Opens)
    (π : fieldTarget ⨯ fieldTarget ⟶ fieldTarget) :
    Over.mk (V.ι ≫ (fieldTarget ⨯ fieldTarget).hom) ⟶ fieldTarget :=
  Over.homMk (V.ι ≫ π.left) (sum_open_projection_base V π)

theorem sum_open_pair_pack (V : (fieldTarget ⨯ fieldTarget).left.Opens) :
    prod.lift (sumOpenProjection V (prod.fst _ _))
      (sumOpenProjection V (prod.snd _ _)) = sumOpenInclusion V := by
  apply prod.hom_ext
  · rw [prod.lift_fst]
    apply Over.OverMorphism.ext
    rfl
  · rw [prod.lift_snd]
    apply Over.OverMorphism.ext
    rfl

theorem sum_open_pair_overlap (V W : (fieldTarget ⨯ fieldTarget).left.Opens)
    (π : fieldTarget ⨯ fieldTarget ⟶ fieldTarget) :
    pullback.fst (sumOpenInclusion V) (sumOpenInclusion W) ≫ sumOpenProjection V π =
    pullback.snd (sumOpenInclusion V) (sumOpenInclusion W) ≫ sumOpenProjection W π := by
  have eq (U : (fieldTarget ⨯ fieldTarget).left.Opens) :
      sumOpenProjection U π = sumOpenInclusion U ≫ π := by
    apply Over.OverMorphism.ext
    rfl
  rw [eq V, eq W, ← Category.assoc, pullback.condition, Category.assoc]

theorem sum_open_pair_eval {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (f : sumPairOpen →ₐ[ℚ] K)
    (V : (fieldTarget ⨯ fieldTarget).left.Opens)
    (u : fieldSource K ⟶ Over.mk (V.ι ≫ (fieldTarget ⨯ fieldTarget).hom))
    (hu : u.left ≫ V.ι =
      (prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right))).left) :
    u ≫ sumOpenProjection V (prod.fst _ _) = fieldChart (f.comp left) ∧
    u ≫ sumOpenProjection V (prod.snd _ _) = fieldChart (f.comp right) := by
  have h : u ≫ sumOpenInclusion V =
      prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right)) := by
    apply Over.OverMorphism.ext
    exact hu
  rw [← sum_open_pair_pack V] at h
  constructor
  · simpa only [Category.assoc, prod.lift_fst] using
      congrArg (fun q : fieldSource K ⟶ fieldTarget ⨯ fieldTarget =>
        q ≫ prod.fst _ _) h
  · simpa only [Category.assoc, prod.lift_snd] using
      congrArg (fun q : fieldSource K ⟶ fieldTarget ⨯ fieldTarget =>
        q ≫ prod.snd _ _) h

end
end Q473.Legendre473.SumOverlap
