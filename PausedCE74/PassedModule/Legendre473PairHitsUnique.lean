import Legendre473FieldHitsUnique
import Legendre473PointNeighborhoodGlue

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem unique_addition_from_pair_hits {ι : Type}
    (U : ι → pairOpenSource.left.Opens)
    (hits : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)),
      ∃ i, ∃ z : (fieldSource L).left,
        (prod.lift (fieldPoint p) (fieldPoint q)).left z ∈ U i)
    (charts : ∀ i, addition_chart_value (U i)) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  refine unique_actual_addition_of_field_hits U ?_ charts
  intro L inst u
  obtain ⟨r, hr⟩ := Spec.map_surjective (u ≫ pairOpenSource.hom)
  letI : Algebra ℚ L := r.hom.toAlgebra
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  let x : fieldSource L ⟶ pairOpenSource := Over.homMk u hr.symm
  obtain ⟨p, hp⟩ := (fieldPoint_bijective (K := L)).surjective (x ≫ prod.fst)
  obtain ⟨q, hq⟩ := (fieldPoint_bijective (K := L)).surjective (x ≫ prod.snd)
  have hx : x = prod.lift (fieldPoint p) (fieldPoint q) := by
    apply prod.hom_ext
    · rw [prod.lift_fst, hp]
    · rw [prod.lift_snd, hq]
  obtain ⟨i, z, hz⟩ := hits L p q
  rw [← hx] at hz
  exact ⟨i, z, hz⟩

end Q473.Legendre473
