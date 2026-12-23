import Mathlib

open scoped TensorProduct nonZeroDivisors
open AlgebraicGeometry CategoryTheory

namespace Q473.SmoothNormal1240

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

/-- On an étale chart the generic fiber is an Artinian domain, hence
the fraction field. Smooth base change then computes its integral closure. -/
theorem chart (R S : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsIntegrallyClosed R] [Algebra R S] [Algebra.IsStandardEtale R S] :
    IsIntegrallyClosed S := by
  let K := FractionRing R
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hm : M ≤ S⁰ :=
    algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul S (le_refl R⁰)
  have field : IsField (S ⊗[R] K) := by
    letI : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    letI : IsLocalization M (K ⊗[R] S) := IsLocalization.tensorRight K R⁰
    letI : IsDomain (K ⊗[R] S) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hm
    letI : Module.Finite K (K ⊗[R] S) := Module.Finite.of_quasiFinite
    letI : IsArtinianRing (K ⊗[R] S) := IsArtinianRing.of_finite K _
    exact (Algebra.TensorProduct.comm R S K).toRingEquiv.toMulEquiv.isField
      (IsArtinianRing.isField_of_isDomain _)
  letI : IsLocalization M (S ⊗[R] K) := IsLocalization.tensor K R⁰
  have inj := IsLocalization.injective (S ⊗[R] K) hm
  letI : IsFractionRing S (S ⊗[R] K) := by
    apply IsLocalization.of_le M S⁰ hm
    intro a ha
    have hn : algebraMap S (S ⊗[R] K) a ≠ 0 :=
      (map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero ha)
    obtain ⟨b, hb⟩ := field.mul_inv_cancel hn
    exact isUnit_of_dvd_one ⟨b, hb.symm⟩
  apply (isIntegrallyClosed_iff (S ⊗[R] K)).mpr
  intro x hx
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  have image (z : S ⊗[R] integralClosure R K) :
      ∃ s : S, algebraMap S (S ⊗[R] K) s =
        (TensorProduct.toIntegralClosure R S K z).val := by
    induction z with
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [map_add, hu, hv, map_add] <;> rfl⟩
    | tmul a b =>
      obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed R)
        (show IsIntegral R b.val from b.property)
      refine ⟨r • a, ?_⟩
      change (r • a) ⊗ₜ[R] (1 : K) = a ⊗ₜ[R] b.val
      rw [← hr, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  obtain ⟨s, hs⟩ := image y
  exact ⟨s, hs.trans (congrArg Subtype.val hy)⟩

theorem smoothDomain (k S : Type*) [Field k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.Smooth k S] : IsIntegrallyClosed S := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  obtain ⟨f, hf, n, alg, tower, std⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have hne : f ≠ 0 := fun h => hf (h.symm ▸ p.zero_mem)
  letI : IsDomain (Localization.Away f) := Localization.Away.isDomain hne
  letI : IsIntegrallyClosed (Localization.Away f) :=
    chart (MvPolynomial (Fin n) k) (Localization.Away f)
  have le : Submonoid.powers f ≤ p.primeCompl :=
    (Submonoid.powers_le.mpr (show f ∈ p.primeCompl from hf))
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away f)
    (Localization.AtPrime p) _ _ le
  letI := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime p) _ _ le
  letI := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime p) _ _ le
  exact isIntegrallyClosed_of_isLocalization _ (p.primeCompl.map
    (algebraMap S (Localization.Away f)))
    (algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ p.primeCompl_le_nonZeroDivisors)

theorem affine {k : Type*} [Field k] {Y : Scheme} [IsIntegral Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (U : Y.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    IsIntegrallyClosed Γ(Y, U) := by
  letI := ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField k)).toField
  have h := f.smooth_appLE (isAffineOpen_top _) hU (by simp)
  letI := (f.appLE ⊤ U (by simp)).hom.toAlgebra
  haveI := h.toAlgebra
  exact smoothDomain Γ(Spec (CommRingCat.of k), ⊤) Γ(Y, U)

end Q473.SmoothNormal1240
