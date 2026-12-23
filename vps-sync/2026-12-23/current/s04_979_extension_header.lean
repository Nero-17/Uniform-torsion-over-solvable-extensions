import Mathlib

open Polynomial
namespace Q473Plus.Effect.Search979.Witness

noncomputable def headerPolynomial {K : Type} [Field K] (dPred : ℕ)
    (coeff : Fin (dPred + 1) → K) : K[X] :=
  X ^ (dPred + 1) + ∑ i : Fin (dPred + 1), C (coeff i) * X ^ (i : ℕ)

theorem extensionHeader (K L : Type) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    ∃ b : PowerBasis K L, ∃ dPred : ℕ, ∃ coeff : Fin (dPred + 1) → K,
      dPred + 1 = b.dim ∧
      headerPolynomial dPred coeff = minpoly K b.gen ∧
      Irreducible (headerPolynomial dPred coeff) ∧
      aeval b.gen (headerPolynomial dPred coeff) = 0 := by
  let b := Field.powerBasisOfFiniteOfSeparable K L
  let p := minpoly K b.gen
  have hm : p.Monic := minpoly.monic b.isIntegral_gen
  have hp : 0 < p.natDegree := minpoly.natDegree_pos b.isIntegral_gen
  let d := p.natDegree - 1
  have hd : d + 1 = p.natDegree := Nat.sub_add_cancel hp
  let c : Fin (d + 1) → K := fun i => p.coeff i.val
  have he : headerPolynomial d c = p := by
    have hs : (∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)) =
        ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) (d + 1)
    unfold headerPolynomial
    rw [hs, hd]
    have expn := p.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul, add_comm] at expn
    exact expn.symm
  refine ⟨b, d, c, hd.trans b.natDegree_minpoly, he, ?_, ?_⟩
  · rw [he]
    exact minpoly.irreducible b.isIntegral_gen
  · rw [he]
    exact minpoly.aeval K b.gen

#print axioms extensionHeader
end Q473Plus.Effect.Search979.Witness
