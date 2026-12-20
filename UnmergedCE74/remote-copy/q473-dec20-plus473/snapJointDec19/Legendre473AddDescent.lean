import Legendre473AddGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.Legendre473

theorem glue_add_by_field_values {T X : Over (Spec (.of ℚ))} {ι : Type*}
    [IsReduced T.left] [IsSeparated X.hom]
    (U : ι → T.left.Opens) (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ T.hom) ⟶ X)
    (value : ∀ (L : Type) [Field L], (Spec (.of L) ⟶ T.left) → (Spec (.of L) ⟶ X.left))
    (hf : ∀ i (L : Type) [Field L] (p : Spec (.of L) ⟶ (U i).toScheme),
      p ≫ (f i).left = value L (p ≫ (U i).ι)) :
    ∃! g : T ⟶ X, ∀ i, (U i).ι ≫ g.left = (f i).left := by
  apply glue_add_over U hU f
  intro i j
  letI : IsReduced (pullback (U i).ι (U j).ι) :=
    isReduced_of_isOpenImmersion (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)
  have hw : pullback.fst (U i).ι (U j).ι ≫ (f i).left ≫ X.hom =
      pullback.snd (U i).ι (U j).ι ≫ (f j).left ≫ X.hom := by
    rw [Over.w, Over.w]
    exact pullback.condition_assoc T.hom
  refine ext_of_fromSpecResidueField_eq _ _ X.hom Set.univ dense_univ ?_
    (by simpa only [Category.assoc] using hw)
  intro z _
  rw [← Category.assoc, ← Category.assoc, hf, hf, Category.assoc, Category.assoc,
    pullback.condition]

end Q473.Legendre473
