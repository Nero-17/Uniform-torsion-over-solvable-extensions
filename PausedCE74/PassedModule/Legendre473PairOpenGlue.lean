import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev pairOpenSource := fieldTarget ⨯ fieldTarget

theorem pair_open_glue {ι : Type} (U : ι → pairOpenSource.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (hf : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ (f i).left =
      pullback.snd (U i).ι (U j).ι ≫ (f j).left)
    (eval : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)),
      ∃ i : ι, ∃ a : (fieldSource L).left ⟶ (U i).toScheme,
        ∃ z : fieldSource L ⟶ fieldTarget,
        a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left ∧
        a ≫ (f i).left = z.left ∧
        pointEquiv L ((fieldPointEquiv L).symm z) = pointEquiv L p + pointEquiv L q) :
    ∃! plus : pairOpenSource ⟶ fieldTarget,
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧ ActualPairAddition plus := by
  let cover := pairOpenSource.left.openCoverOfIsOpenCover U hU
  let m : pairOpenSource.left ⟶ fieldTarget.left :=
    cover.glueMorphisms (fun i => (f i).left) hf
  have hm (i : ι) : (U i).ι ≫ m = (f i).left :=
    cover.ι_glueMorphisms (fun j => (f j).left) hf i
  have hw : m ≫ fieldTarget.hom = pairOpenSource.hom := by
    refine cover.hom_ext _ _ fun i => ?_
    change (U i).ι ≫ m ≫ fieldTarget.hom = (U i).ι ≫ pairOpenSource.hom
    rw [← Category.assoc, hm i]
    exact Over.w (f i)
  let plus : pairOpenSource ⟶ fieldTarget := Over.homMk m hw
  refine ⟨plus, ⟨hm, ?_⟩, ?_⟩
  · intro L inst alg char p q
    obtain ⟨i, a, z, ha, hz, he⟩ := eval L p q
    have eq : prod.lift (fieldPoint p) (fieldPoint q) ≫ plus = z := by
      apply Over.OverMorphism.ext
      change (prod.lift (fieldPoint p) (fieldPoint q)).left ≫ m = z.left
      rw [← ha, Category.assoc, hm, hz]
    rw [eq]
    exact he
  · intro g hg
    apply Over.OverMorphism.ext
    exact cover.hom_ext g.left m fun i => (hg.1 i).trans (hm i).symm

end Q473.Legendre473
