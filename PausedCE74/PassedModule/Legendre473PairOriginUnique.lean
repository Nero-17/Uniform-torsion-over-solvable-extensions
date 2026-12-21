import Legendre473PairOriginSections

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [Algebra ℚ L]

theorem pair_origin_unique (x : fieldSource L ⟶ fieldTarget ⨯ fieldTarget)
    (hl : x ≫ prod.fst = fieldPoint (K := L) none)
    (hr : x ≫ prod.snd = fieldPoint (K := L) none) :
    x = prod.lift (fieldPoint (K := L) none) (fieldPoint (K := L) none) ∧
    x.left ≫ (fieldTarget ⨯ fieldTarget).hom = (fieldSource L).hom ∧
    (x ≫ prod.fst).left ≫ fieldTarget.hom = (fieldSource L).hom ∧
    (x ≫ prod.snd).left ≫ fieldTarget.hom = (fieldSource L).hom := by
  refine ⟨?_, Over.w x, Over.w (x ≫ prod.fst), Over.w (x ≫ prod.snd)⟩
  apply prod.hom_ext
  · rw [prod.lift_fst, hl]
  · rw [prod.lift_snd, hr]

theorem pair_origin_sections_value
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (hl : prod.lift (terminal.from fieldTarget ≫ infinityOrigin) (𝟙 fieldTarget) ≫
      plus = 𝟙 fieldTarget)
    (hr : prod.lift (𝟙 fieldTarget) (terminal.from fieldTarget ≫ infinityOrigin) ≫
      plus = 𝟙 fieldTarget)
    (x : fieldSource L ⟶ fieldTarget ⨯ fieldTarget)
    (hx : x ≫ prod.fst = fieldPoint (K := L) none)
    (hy : x ≫ prod.snd = fieldPoint (K := L) none) :
    x ≫ plus = fieldPoint (K := L) none := by
  rw [(pair_origin_unique x hx hy).1]
  exact (pair_origin_sections plus hl hr L none).1

end Q473.Legendre473