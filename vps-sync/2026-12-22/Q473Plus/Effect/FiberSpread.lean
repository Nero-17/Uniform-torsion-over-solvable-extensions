import Q473Plus.Effect.SpreadEquiv
import Mathlib.RingTheory.Localization.BaseChange
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
variable {A B C : Type} [CommRing A] [IsDomain A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]
theorem spread_tensor {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra.FiniteType A B] [Algebra.FiniteType A C] [IsNoetherianRing B] [IsNoetherianRing C]
    (e : (K ⊗[A] B) ≃ₐ[K] (K ⊗[A] C)) :
    ∃ a : A, a ≠ 0 ∧ Nonempty (Localization.Away (algebraMap A B a) ≃ₐ[A]
      Localization.Away (algebraMap A C a)) := by
  exact spread_equiv (B := B) (C := C) (((Algebra.TensorProduct.comm A B K).trans
    (e.restrictScalars A)).trans (Algebra.TensorProduct.comm A K C))
#print axioms spread_tensor
theorem tensor_cancel (A B E : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Field E] [Algebra A E] (a : A) (ha : algebraMap A E a ≠ 0) :
    Nonempty ((E ⊗[A] Localization.Away (algebraMap A B a)) ≃ₐ[E] E ⊗[A] B) := by
  let g := algebraMap A B a
  let t := (1 : E) ⊗ₜ[A] g
  have ht : IsUnit t := by
    change IsUnit ((Algebra.TensorProduct.includeRight : B →ₐ[A] E ⊗[A] B) (algebraMap A B a))
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply A E (E ⊗[A] B)]
    exact (isUnit_iff_ne_zero.mpr ha).map _
  exact ⟨(IsLocalization.Away.tensorProductEquivTMulRight A E g (Localization.Away g)).trans
    ((IsLocalization.atUnit (R := E ⊗[A] B) (S := Localization.Away t) t ht).symm.restrictScalars E)⟩
#print axioms tensor_cancel
theorem spread_specialize {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra.FiniteType A B] [Algebra.FiniteType A C] [IsNoetherianRing B] [IsNoetherianRing C]
    (e : (K ⊗[A] B) ≃ₐ[K] (K ⊗[A] C)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      Nonempty ((E ⊗[A] B) ≃ₐ[E] E ⊗[A] C) := by
  obtain ⟨a,ha,⟨i⟩⟩ := spread_tensor e
  refine ⟨a,ha,?_⟩
  intro E _ _ hn
  obtain ⟨j⟩ := tensor_cancel A B E a hn
  obtain ⟨l⟩ := tensor_cancel A C E a hn
  exact ⟨j.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) i).trans l)⟩
#print axioms spread_specialize
theorem choose_numerator (A B K : Type) [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Field K] [Algebra A K] [IsFractionRing A K] (x : K ⊗[A] B) :
    ∃ b : B, Associated ((1 : K) ⊗ₜ[A] b) x ∧
      Nonempty ((K ⊗[A] Localization.Away b) ≃ₐ[K] Localization.Away x) := by
  let T := K ⊗[A] B
  let : Algebra B T := Algebra.TensorProduct.rightAlgebra
  obtain ⟨a,ha,b,hb⟩ := clear_values A B T x
  have unit : IsUnit (algebraMap A T a) := by
    rw [IsScalarTower.algebraMap_apply A K T]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)).map _
  have assoc : Associated ((1 : K) ⊗ₜ[A] b) x := by
    change Associated (algebraMap B T b) x
    rw [← hb,mul_comm]
    exact associated_mul_unit_left _ _ unit
  let y := (1 : K) ⊗ₜ[A] b
  have : IsLocalization.Away y (Localization.Away x) :=
    IsLocalization.Away.of_associated assoc.symm
  let e := IsLocalization.algEquiv (Submonoid.powers y) (Localization.Away y) (Localization.Away x)
  exact ⟨b,assoc,⟨(IsLocalization.Away.tensorProductEquivTMulRight A K b
    (Localization.Away b)).trans (e.restrictScalars K)⟩⟩
#print axioms choose_numerator
theorem spread_basic {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    [IsNoetherianRing A] [Algebra.FiniteType A B] [Algebra.FiniteType A C]
    (x : K ⊗[A] B) (y : K ⊗[A] C)
    (e : Localization.Away x ≃ₐ[K] Localization.Away y) :
    ∃ (b : B) (c : C) (a : A), a ≠ 0 ∧ Associated ((1 : K) ⊗ₜ[A] b) x ∧
      Associated ((1 : K) ⊗ₜ[A] c) y ∧
      ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      Nonempty (Localization.Away ((1 : E) ⊗ₜ[A] b) ≃ₐ[E]
        Localization.Away ((1 : E) ⊗ₜ[A] c)) := by
  obtain ⟨b,hb,⟨i⟩⟩ := choose_numerator A B K x
  obtain ⟨c,hc,⟨j⟩⟩ := choose_numerator A C K y
  have : Algebra.FiniteType A (Localization.Away b) := Algebra.FiniteType.trans (R := A) (S := B) inferInstance inferInstance
  have : Algebra.FiniteType A (Localization.Away c) := Algebra.FiniteType.trans (R := A) (S := C) inferInstance inferInstance
  have := Algebra.FiniteType.isNoetherianRing A (Localization.Away b)
  have := Algebra.FiniteType.isNoetherianRing A (Localization.Away c)
  obtain ⟨a,ha,h⟩ := spread_specialize (i.trans (e.trans j.symm))
  refine ⟨b,c,a,ha,hb,hc,?_⟩
  intro E _ _ hn
  obtain ⟨u⟩ := h E hn
  exact ⟨(IsLocalization.Away.tensorProductEquivTMulRight A E b (Localization.Away b)).symm.trans
    (u.trans (IsLocalization.Away.tensorProductEquivTMulRight A E c (Localization.Away c)))⟩
#print axioms spread_basic
end Q473Plus.Effect.RelativeConstants
