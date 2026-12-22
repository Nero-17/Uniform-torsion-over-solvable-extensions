import Q473Plus.Effect.RelativeSpread
import Q473Plus.Effect.GenericStandardSmooth
import Q473Plus.Effect.SmoothBot
import Q473Plus.Effect.UniformDropField
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 500000
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
theorem relative_open {A B : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    [Algebra A (algebraicClosure K L)] [IsFractionRing A (algebraicClosure K L)]
    [Algebra A L] [IsScalarTower A (algebraicClosure K L) L]
    (f : B →ₐ[A] L) (hf : Function.Injective f) :
    ∃ (s : B) (a : A) (n : ℕ), s ≠ 0 ∧ a ≠ 0 ∧
      Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away s) ∧
      ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] Localization.Away s)))) ∧
      topologicalKrullDim ↥((basicOpen ((1 : E) ⊗ₜ[A] s) : Set (PrimeSpectrum (E ⊗[A] B)))ᶜ) <
        ringKrullDim (B ⊗[A] (algebraicClosure K L)) := by
  let C := algebraicClosure K L
  have inj : Function.Injective (algebraMap A B) := by
    intro x y h
    apply IsFractionRing.injective A C
    apply (algebraMap C L).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,← f.commutes,← f.commutes,h]
  have : CharZero (FractionRing A) :=
    by
      let φ : FractionRing A →+* C := IsFractionRing.lift (IsFractionRing.injective A C)
      constructor
      intro x y eq
      have eq' := congrArg φ eq
      rw [map_natCast,map_natCast] at eq'
      exact Nat.cast_injective (R := C) eq'
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp (show Algebra.FiniteType A B from inferInstance)
  obtain ⟨s,hs,n,sm⟩ := generic_standard_smooth A B (smooth_at_bot A B inj)
  have u := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f hf).mpr hs)
  let j : Localization.Away s →+* L := IsLocalization.Away.lift s (g := f.toRingHom) u
  have je (x : B) : j (algebraMap B _ x) = f x := IsLocalization.Away.lift_eq s u x
  let g : Localization.Away s →ₐ[A] L := ⟨j,fun x => by
    change j (algebraMap A _ x) = _
    rw [IsScalarTower.algebraMap_apply A B (Localization.Away s),je,f.commutes]⟩
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨⟨b,y⟩,ht⟩ := IsLocalization.surj (Submonoid.powers s) x
    change x * algebraMap B _ y.val = algebraMap B _ b at ht
    have hb := congrArg j ht
    change j x = 0 at hx
    rw [map_mul,hx,zero_mul,je] at hb
    have be : b = 0 := hf (hb.symm.trans (map_zero _).symm)
    rw [be,map_zero] at ht
    exact (IsLocalization.map_units (Localization.Away s) y).mul_left_inj.mp (ht.trans (zero_mul _).symm)
  have : IsDomain (Localization.Away s) := Function.Injective.isDomain g hg
  have : Algebra.FiniteType A (Localization.Away s) := Algebra.FiniteType.trans (R := A) (S := B) inferInstance inferInstance
  obtain ⟨r,hr,gi⟩ := relative_smooth_spread K L n g hg
  obtain ⟨a,ha,div,bd⟩ := uniform_drop_field A C B inj s hs r hr
  refine ⟨s,a,n,hs,ha,sm,?_⟩
  intro E _ _ he
  exact ⟨gi E (fun h => he (zero_dvd_iff.mp (h ▸ map_dvd (algebraMap A E) div))),bd E he⟩
#print axioms relative_open
end Q473Plus.Effect.RelativeConstants
