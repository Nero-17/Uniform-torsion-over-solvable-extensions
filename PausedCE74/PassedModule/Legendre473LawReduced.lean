import Legendre473LawExt

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace Q473.Variety.Law

private theorem reduced_etale {R A : Type} [CommRing R] [IsDomain R] [CommRing A]
    (g : R →+* A) (hg : g.Etale) : _root_.IsReduced A := by
  algebraize [g]
  let F := FractionRing R
  let f := Algebra.TensorProduct.includeRight (R := R) (A := F) (B := A)
  have hf : Function.Injective f := by
    have e : ⇑f = (LinearMap.rTensor A (Algebra.ofId R F).toLinearMap).comp
        (Algebra.TensorProduct.lid R A).symm.toLinearMap := by
      ext x
      simp [f]
    rw [e]
    have hinj : Function.Injective (LinearMap.rTensor A (Algebra.ofId R F).toLinearMap) := by
      apply Module.Flat.rTensor_preserves_injective_linearMap
      exact IsFractionRing.injective R F
    intro x y h
    apply (Algebra.TensorProduct.lid R A).symm.injective
    exact hinj h
  haveI := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[R] A)
  exact isReduced_of_injective f hf

theorem reduced_of_smooth {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, _, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
    haveI : Nonempty U := ⟨⟨f x, e hx⟩⟩
    obtain ⟨n, g, _, hg⟩ := hs.exists_etale_mvPolynomial
    haveI : _root_.IsReduced Γ(X, V) := reduced_etale g hg
    haveI : AlgebraicGeometry.IsReduced V := isReduced_of_isOpenImmersion hV.isoSpec.hom
    let z : V := ⟨x, hx⟩
    have hstalk {Y Z : Scheme.{0}} (i : Y ⟶ Z) [IsOpenImmersion i] (y : Y) :
        IsIso (i.stalkMap y) := by infer_instance
    haveI := hstalk V.ι z
    have reducedStalk (Y : Scheme.{0}) [AlgebraicGeometry.IsReduced Y] (y : Y) :
        _root_.IsReduced (Y.presheaf.stalk y) := by infer_instance
    haveI := reducedStalk V.toScheme z
    let eStalk := (asIso (V.ι.stalkMap z)).commRingCatIsoToRingEquiv
    exact isReduced_of_injective eStalk.toRingHom eStalk.injective
  exact isReduced_of_isReduced_stalk _

theorem reduced_open_intersection {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] (U V : X.Opens) :
    AlgebraicGeometry.IsReduced (U ⊓ V).toScheme := by
  letI := reduced_of_smooth f
  exact isReduced_of_isOpenImmersion (U ⊓ V).ι

theorem ext {K : Type} [Field K] (T X : Over (Spec (.of K))) [Smooth T.hom]
    [IsSeparated X.hom] (f g : T ⟶ X)
    (h : ∀ (L : Type) [Field L] (s : Spec (.of L) ⟶ Spec (.of K))
      (u : Over.mk s ⟶ T), u ≫ f = u ≫ g) : f = g := by
  haveI := reduced_of_smooth T.hom
  exact ext_reduced T X f g h

end Q473.Variety.Law

