import Mathlib

noncomputable section

namespace Q473.FormRank2832

open Module KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5000

variable (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k]

-- First localize the polynomial algebra at the generic point, then pass
-- from the purely transcendental subfield to the separable extension.
theorem differential_basis {n : ℕ} (h : Algebra.trdeg k K = n) :
    Nonempty (Basis (Fin n) K Ω[K⁄k]) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨e⟩ := Cardinal.eq.mp
    (hx.cardinalMk_eq_trdeg.trans (h.trans (Cardinal.mk_fin n).symm))
  let F := IntermediateField.adjoin k (Set.range x)
  let P := MvPolynomial ι k
  let a := hx.1.aevalEquiv
  let j : P →ₐ[k] F :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).comp
      a.toAlgHom
  letI : Algebra P F := j.toRingHom.toAlgebra
  letI : IsScalarTower k P F :=
    IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  letI : IsFractionRing P F :=
    IsFractionRing.of_ringEquiv_left a.toRingEquiv (fun _ => rfl)
  letI : Algebra.FormallyEtale P F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let b : Basis ι F Ω[F⁄k] :=
    ((mvPolynomialBasis k ι).baseChange F).map
      (tensorKaehlerEquivOfFormallyEtale k P F)
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  letI : Algebra.IsAlgebraic F K := hx.isAlgebraic_field
  letI : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  exact ⟨((b.baseChange K).map (tensorKaehlerEquivOfFormallyEtale k F K)).reindex e⟩

-- The type is the unfolding of SchemeSetting.PluriForm k K n m.
def pluriFormEquiv {n : ℕ} (h : Algebra.trdeg k K = n) (m : ℕ) :
    TensorPower K m (⋀[K]^n (Ω[K⁄k])) ≃ₗ[K] K := by
  classical
  let b := Classical.choice (differential_basis k K h)
  letI : Module.Finite K Ω[K⁄k] := Module.Finite.of_basis b
  have hd : finrank K Ω[K⁄k] = n := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  let vol : (⋀[K]^n (Ω[K⁄k])) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq (⋀[K]^n (Ω[K⁄k])) K (by rw [exteriorPower.finrank_eq, hd, Nat.choose_self,
      Module.finrank_self])
  exact (PiTensorProduct.congr (R := K)
    (s := fun _ : Fin m => ⋀[K]^n (Ω[K⁄k])) (t := fun _ : Fin m => K)
    (fun _ => vol)).trans (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv

theorem pluriForm_finrank {n : ℕ} (h : Algebra.trdeg k K = n) (m : ℕ) :
    finrank K (TensorPower K m (⋀[K]^n (Ω[K⁄k]))) = 1 :=
  (pluriFormEquiv k K h m).finrank_eq.trans (Module.finrank_self K)

end Q473.FormRank2832
