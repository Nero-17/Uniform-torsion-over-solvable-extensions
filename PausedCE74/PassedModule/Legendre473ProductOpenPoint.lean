import Legendre473SumOpenRestriction

noncomputable section
namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

private abbrev productSource473 := fieldTarget ⨯ fieldTarget

def productChart473 (V W : fieldTarget.left.Opens) : productSource473.left.Opens :=
  (prod.fst : productSource473 ⟶ fieldTarget).left ⁻¹ᵁ V ⊓
  (prod.snd : productSource473 ⟶ fieldTarget).left ⁻¹ᵁ W

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem product_chart_field_lift (V W : fieldTarget.left.Opens)
    (x y : fieldSource K ⟶ fieldTarget)
    (hx : x.left (default : PrimeSpectrum K) ∈ V)
    (hy : y.left (default : PrimeSpectrum K) ∈ W) :
    ∃ u : fieldSource K ⟶ Over.mk ((productChart473 V W).ι ≫ productSource473.hom),
      u.left ≫ (productChart473 V W).ι = (prod.lift x y).left := by
  let j := (productChart473 V W).ι
  have hr : Set.range (prod.lift x y).left ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    change PrimeSpectrum K at t
    rw [Subsingleton.elim t (default : PrimeSpectrum K)]
    refine ⟨⟨_, ?_⟩, rfl⟩
    constructor
    · change (prod.lift x y ≫ prod.fst).left (default : PrimeSpectrum K) ∈ V
      rw [prod.lift_fst]
      exact hx
    · change (prod.lift x y ≫ prod.snd).left (default : PrimeSpectrum K) ∈ W
      rw [prod.lift_snd]
      exact hy
  let a := IsOpenImmersion.lift j (prod.lift x y).left hr
  have ha : a ≫ j = (prod.lift x y).left := IsOpenImmersion.lift_fac _ _ _
  have hw : a ≫ j ≫ productSource473.hom = (fieldSource K).hom := by
    rw [← Category.assoc, ha]
    exact Over.w (prod.lift x y)
  exact ⟨Over.homMk a hw, ha⟩

theorem sum_product_chart_point (V W : fieldTarget.left.Opens)
    (f : sumPairOpen →ₐ[ℚ] K)
    (hx : (fieldChart (f.comp left)).left (default : PrimeSpectrum K) ∈ V)
    (hy : (fieldChart (f.comp right)).left (default : PrimeSpectrum K) ∈ W) :
    ∃ u : fieldSource K ⟶ Over.mk ((productChart473 V W).ι ≫ productSource473.hom),
      u.left ≫ (productChart473 V W).ι =
        (prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right))).left :=
  product_chart_field_lift V W _ _ hx hy

end Q473.Legendre473.SumOverlap
