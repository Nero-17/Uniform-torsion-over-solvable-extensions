import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.Legendre473

theorem glue_add_over {T X : Over (Spec (.of ℚ))} {ι : Type*}
    (U : ι → T.left.Opens) (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ T.hom) ⟶ X)
    (hf : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ (f i).left =
      pullback.snd (U i).ι (U j).ι ≫ (f j).left) :
    ∃! g : T ⟶ X, ∀ i, (U i).ι ≫ g.left = (f i).left := by
  let cover := T.left.openCoverOfIsOpenCover U hU
  let m : T.left ⟶ X.left := cover.glueMorphisms (fun i => (f i).left) hf
  have hm (i : ι) : (U i).ι ≫ m = (f i).left :=
    cover.ι_glueMorphisms (fun j => (f j).left) hf i
  have hw : m ≫ X.hom = T.hom := by
    refine cover.hom_ext _ _ fun i => ?_
    change (U i).ι ≫ m ≫ X.hom = (U i).ι ≫ T.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ X.hom) (hm i)).trans (Over.w (f i)))
  refine ⟨Over.homMk m hw, hm, ?_⟩
  intro g hg
  apply Over.OverMorphism.ext
  exact cover.hom_ext g.left m fun i => (hg i).trans (hm i).symm

end Q473.Legendre473
