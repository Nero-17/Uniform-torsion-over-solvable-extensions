import Legendre473RefinedDeltaCubicOverlap
import Legendre473CubicMixedOverlap
import Legendre473DecodedPair
import Legendre473LawReduced
import Legendre473LawSmooth
import Legendre473SmoothGlued

namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem deltaCubicOpenExt97 [IsSeparated fieldTarget.hom]
    (U V : (fieldTarget ⨯ fieldTarget).left.Opens)
    (f g' : Over.mk ((U ⊓ V).ι ≫ (fieldTarget ⨯ fieldTarget).hom) ⟶ fieldTarget)
    (charts : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (w : fieldSource L ⟶ Over.mk ((U ⊓ V).ι ≫ (fieldTarget ⨯ fieldTarget).hom)),
      ∃ (p q : Chart false →ₐ[ℚ] L)
    (g : refinedSecondRing inversePairDelta inversePairDX →ₐ[ℚ] L)
    (hl : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta) ≫
      Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom))
    (hr : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond inversePairDelta inversePairDX ≫ refinedSpecFirst inversePairDelta) ≫
      Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
      Spec.map (CommRingCat.ofHom q.toRingHom)) 
    (c : RefinedCubicEval.Source →ₐ[ℚ] L)
    (cl : Spec.map (CommRingCat.ofHom c.toRingHom) ≫
      (refinedSpecSecond inversePairCubic sumPairDen ≫ refinedSpecFirst inversePairCubic) ≫
      Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom))
    (cr : Spec.map (CommRingCat.ofHom c.toRingHom) ≫
      (refinedSpecSecond inversePairCubic sumPairDen ≫ refinedSpecFirst inversePairCubic) ≫
      Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
      Spec.map (CommRingCat.ofHom q.toRingHom)),
        (∀ (j e : L) (hj : (q (y false)-p (y false))*j = 1)
          (he : inversePairA (p (x false)) (q (x false))
            ((q (x false)-p (x false))*j)*e = 1),
          (w ≫ f).left = (fieldChart (inversePairEval p q j e hj he)).left) ∧
        (w ≫ g').left = Spec.map (CommRingCat.ofHom c.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom RefinedCubicEval.output.toRingHom) ≫ legendreInr)) :
    f = g' := by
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
  obtain ⟨p,q,g,hl,hr,c,cl,cr,hf,hg⟩ := charts L w
  obtain ⟨j,e,hj,he,h⟩ := refinedDeltaCubicOverlap473 p q g hl hr c cl cr
  apply Over.OverMorphism.ext
  exact (hf j e hj he).trans (h.trans hg.symm)

end Q473.Legendre473
