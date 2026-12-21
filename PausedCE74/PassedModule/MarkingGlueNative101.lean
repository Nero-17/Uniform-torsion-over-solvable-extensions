import MarkingOpenCoverNative100
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
theorem marking_glue101 {Y : Scheme}
    (f : ∀ i, (markingCover100 F E).X i ⟶ Y)
    (compat : ∀ i j, pullback.fst ((markingCover100 F E).f i) ((markingCover100 F E).f j) ≫ f i =
      pullback.snd ((markingCover100 F E).f i) ((markingCover100 F E).f j) ≫ f j) :
    ∃! g : (markingOpen100 F E).toScheme ⟶ Y, ∀ i, (markingCover100 F E).f i ≫ g = f i := by
  let U := markingCover100 F E
  refine ⟨U.glueMorphisms f compat,U.ι_glueMorphisms f compat,?_⟩
  intro g hg
  apply U.hom_ext
  intro i
  exact (hg i).trans (U.ι_glueMorphisms f compat i).symm

#print axioms marking_glue101
end Q473Plus.Lie.Grid.Model
