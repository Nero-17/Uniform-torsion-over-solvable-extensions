import Legendre473CubicMixedOverlap
import Legendre473DecodedPair
import Legendre473LawReduced
import Legendre473LawSmooth
import Legendre473SmoothGlued

namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem cubic_mixed_open_ext
    [IsSeparated fieldTarget.hom]
    (U V : (fieldTarget ⨯ fieldTarget).left.Opens)
    {C M : Over (Spec (.of ℚ))}
    (c : C ⟶ fieldTarget ⨯ fieldTarget) (m : M ⟶ fieldTarget ⨯ fieldTarget)
    (sc : C ⟶ fieldTarget) (sm : M ⟶ fieldTarget)
    (a : Over.mk ((U ⊓ V).ι ≫ (fieldTarget ⨯ fieldTarget).hom) ⟶ C)
    (b : Over.mk ((U ⊓ V).ι ≫ (fieldTarget ⨯ fieldTarget).hom) ⟶ M)
    (same : a ≫ c = b ≫ m)
    (hc : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (u : fieldSource L ⟶ C), decodedValue473 (u ≫ sc) =
        decodedValue473 (u ≫ c ≫ prod.fst) + decodedValue473 (u ≫ c ≫ prod.snd))
    (hm : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (u : fieldSource L ⟶ M), decodedValue473 (u ≫ sm) =
        decodedValue473 (u ≫ m ≫ prod.fst) + decodedValue473 (u ≫ m ≫ prod.snd)) :
    a ≫ sc = b ≫ sm := by
  letI : Smooth fieldTarget.hom := legendreToBase_smooth
  letI := Q473.Variety.Law.prod_smooth fieldTarget fieldTarget
  letI : AlgebraicGeometry.IsReduced
      (Over.mk ((U ⊓ V).ι ≫ (fieldTarget ⨯ fieldTarget).hom)).left :=
    Q473.Variety.Law.reduced_open_intersection (fieldTarget ⨯ fieldTarget).hom U V
  apply Q473.Variety.Law.ext_reduced
  intro L inst s
  obtain ⟨r, rfl⟩ := Spec.map_surjective s
  letI : Algebra ℚ L := r.hom.toAlgebra
  letI : CharZero L := ⟨by
    intro x y h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  intro w
  have h : (w ≫ a) ≫ c = (w ≫ b) ≫ m := by
    rw [Category.assoc, same, Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  apply (fieldPointEquiv L).symm.injective
  apply (pointEquiv L).injective
  change decodedValue473 ((w ≫ a) ≫ sc) = decodedValue473 ((w ≫ b) ≫ sm)
  rw [hc L (w ≫ a), hm L (w ≫ b)]
  simpa only [← Category.assoc] using congrArg
    (fun x : fieldSource L ⟶ fieldTarget ⨯ fieldTarget =>
      decodedValue473 (x ≫ prod.fst) + decodedValue473 (x ≫ prod.snd)) h

end Q473.Legendre473
