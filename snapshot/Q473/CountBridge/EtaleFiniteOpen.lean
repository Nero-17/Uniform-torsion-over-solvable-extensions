import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Finite

/-! The relative dimension zero case of affine factorisation. -/

open CategoryTheory
open scoped TensorProduct
namespace Q473.CountBridge
universe u

/-- The affine algebra embeds into its finite generic fibre. -/
private theorem etale_algebraic (R S : Type u) [CommRing R] [CommRing S]
    [IsDomain R] [Algebra R S] [Algebra.Etale R S] : Algebra.IsAlgebraic R S := by
  have : Module.Finite (FractionRing R) (FractionRing R ⊗[R] S) :=
    Algebra.FormallyUnramified.finite_of_free _ _
  have : Algebra.IsAlgebraic R (FractionRing R ⊗[R] S) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic (FractionRing R) (FractionRing R ⊗[R] S))
  exact Algebra.IsAlgebraic.of_injective (Algebra.TensorProduct.includeRight (A := FractionRing R))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R)))

private theorem finite_tensor_of_integral_multiples {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    (s : Finset S) (hs : Algebra.adjoin R (s : Set S) = ⊤)
    (r : R) (hint : ∀ x ∈ s, IsIntegral R (r • x))
    (T : Type u) [CommRing T] [Algebra R T] (hr : IsUnit (algebraMap R T r)) :
    Module.Finite T (T ⊗[R] S) := by
  have gen := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ hs
  have integral : ∀ z ∈ ((1 : T) ⊗ₜ[R] ·) '' (s : Set S), IsIntegral T z := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp hr
    have h := (hint x hx).map
      (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S)
    rw [map_smul, ← IsScalarTower.algebraMap_smul T] at h
    have h' := (h.tower_top (A := T)).smul a
    rw [smul_smul, ha, one_smul] at h'
    exact h'
  have fg := fg_adjoin_of_finite (s.finite_toSet.image _) integral
  rw [gen] at fg
  exact ⟨fg⟩

/-- After clearing one denominator, any base change inverting it is finite. -/
private theorem etale_finite_after_base_change {R S : CommRingCat.{u}} [IsDomain R]
    (f : R ⟶ S) (hf : f.hom.Etale) :
    ∃ r : R, r ≠ 0 ∧ ∀ {T P : CommRingCat.{u}} {g : R ⟶ T} {i : S ⟶ P} {j : T ⟶ P},
      IsPushout f g i j → IsUnit (g r) → j.hom.Finite := by
  algebraize [f.hom]
  have : Algebra.IsAlgebraic R S := etale_algebraic R S
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  obtain ⟨r,hr,hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R s
  refine ⟨r,hr,?_⟩
  intro T P g i j h hu
  algebraize [g.hom, i.hom, j.hom, i.hom.comp f.hom]
  have : IsScalarTower R T P := .of_algebraMap_eq' <| congr($(h.1.1).hom)
  have : Algebra.IsPushout R T S P := (CommRingCat.isPushout_iff_isPushout.mp h).symm
  have : Module.Finite T (T ⊗[R] S) := finite_tensor_of_integral_multiples s hs r hint T hu
  exact Module.Finite.equiv (Algebra.IsPushout.equiv R T S P).toLinearEquiv

open AlgebraicGeometry TopologicalSpace

set_option backward.isDefEq.respectTransparency.types false in
/-- A smooth affine map of relative dimension zero over an integral affine
base becomes finite over a nonempty affine open of the base. -/
theorem exists_finite_open_of_smooth_zero {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsIntegral Y] (f : X ⟶ Y) [SmoothOfRelativeDimension 0 f] :
    ∃ V : Y.Opens, IsAffine V ∧ Nonempty V ∧ AlgebraicGeometry.IsFinite (f ∣_ V) := by
  have he := (Etale.iff_smoothOfRelativeDimension_zero f).mpr inferInstance
  obtain ⟨r,hr,h⟩ := etale_finite_after_base_change f.appTop
    (HasRingHomProperty.appTop (P := @Etale) f he)
  have ha : IsAffine (Y.basicOpen r) := (isAffineOpen_top Y).basicOpen r
  refine ⟨Y.basicOpen r,ha,?_,?_⟩
  · have hn : Y.basicOpen r ≠ ⊥ := fun e => hr ((basicOpen_eq_bot_iff r).mp e)
    rw [Ne, ← Opens.not_nonempty_iff_eq_bot, Classical.not_not] at hn
    obtain ⟨y,hy⟩ := hn
    exact ⟨⟨y,hy⟩⟩
  · have pb := isPullback_morphismRestrict f (Y.basicOpen r)
    rw [HasAffineProperty.iff_of_isAffine (P := @AlgebraicGeometry.IsFinite)]
    refine ⟨IsAffine.of_isPullback pb, h (isPushout_appTop_of_isPullback pb.flip) ?_⟩
    exact IsLocalization.Away.algebraMap_isUnit (S := Γ(Y.basicOpen r, ⊤)) r

end Q473.CountBridge
