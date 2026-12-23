import s04_1240_2_affine_self_flat_data
import s04_1240_2_self_flat_pullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Q473.FF1240
universe u

set_option backward.isDefEq.respectTransparency.types false in
private theorem transport_self_flat {X Y X' Y' : Scheme.{u}}
    (g : X ⟶ Y) (h : X' ⟶ Y') (e : Arrow.mk g ≅ Arrow.mk h)
    (p : AlgebraicGeometry.Flat (pullback.fst g g)) :
    AlgebraicGeometry.Flat (pullback.fst h h) := by
  let a : X ≅ X' := (Arrow.leftFunc.mapIso e)
  let b : Y ≅ Y' := (Arrow.rightFunc.mapIso e)
  have w : g ≫ b.hom = a.hom ≫ h := e.hom.w.symm
  let k := pullback.map g g h h a.hom a.hom b.hom w w
  haveI : IsIso k := by unfold k; infer_instance
  let cmp : Arrow.mk (pullback.fst g g) ≅ Arrow.mk (pullback.fst h h) :=
    Arrow.isoMk (asIso k) a (by
      change k ≫ pullback.fst h h = pullback.fst g g ≫ a.hom
      exact pullback.lift_fst _ _ _)
  exact (MorphismProperty.arrow_mk_iso_iff @AlgebraicGeometry.Flat cmp).mp p

set_option backward.isDefEq.respectTransparency.types false in
theorem integral_chart_self_flat_data {X Y U : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Surjective f] (i : U ⟶ Y) [IsAffine U] [IsIntegral U]
    (p : AlgebraicGeometry.Flat (pullback.fst f f)) :
    let g := pullback.snd f i
    let R := Γ(U, ⊤)
    let B := Γ(pullback f i, ⊤)
    letI : Algebra R B := g.appTop.hom.toAlgebra
    Function.Injective (algebraMap R B) ∧ Module.Finite R B ∧
      Module.Flat B (B ⊗[R] B) ∧ (Module.Flat R B → AlgebraicGeometry.Flat g) := by
  let g := pullback.snd f i
  obtain ⟨hf, hs, hp⟩ := finite_surjective_self_flat_pullback_1240 f i p
  haveI : IsAffine (pullback f i) := isAffine_of_isAffineHom g
  let e := arrowIsoSpecΓOfIsAffine g
  have fin := (MorphismProperty.arrow_mk_iso_iff @IsFinite e).mp hf
  have sur := (MorphismProperty.arrow_mk_iso_iff @Surjective e).mp hs
  have proj := transport_self_flat g (Spec.map g.appTop) e hp
  letI : Algebra Γ(U, ⊤) Γ(pullback f i, ⊤) := g.appTop.hom.toAlgebra
  obtain ⟨hinj, hfin, ht⟩ := affine_self_flat_data g.appTop fin sur proj
  refine ⟨hinj, hfin, ht, fun h => ?_⟩
  apply (MorphismProperty.arrow_mk_iso_iff @AlgebraicGeometry.Flat e).mpr
  apply AlgebraicGeometry.Flat.SpecMap_iff.mpr
  change RingHom.Flat (algebraMap Γ(U, ⊤) Γ(pullback f i, ⊤))
  exact RingHom.flat_algebraMap_iff.mpr h

end Q473.FF1240
