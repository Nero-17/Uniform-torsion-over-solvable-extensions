import Q473Plus.Effect.SeedEnumeration
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial IntermediateField
variable (K : Type) [Field K] [Encodable K] [DecidableEq K]
def seedCheckedPolynomial (test : K[X] → Bool) (i : ℕ) : K[X] :=
  if test (seedPolynomial K i) then seedPolynomial K i else AddMonoidAlgebra.ofCoeff ⟨{1}, fun i => if i = 1 then 1 else 0, by intro i; by_cases h : i = 1 <;> simp [h]⟩
variable (test : K[X] → Bool) (ok : ∀ p, test p = true ↔ Irreducible p)
include ok in
theorem seedChecked_irreducible (i : ℕ) : Irreducible (seedCheckedPolynomial K test i) := by
  unfold seedCheckedPolynomial
  split
  · exact (ok _).mp ‹_›
  · convert (Polynomial.irreducible_X (R := K)) using 1
    ext i
    change (if i = 1 then (1 : K) else 0) = _
    simp [Polynomial.coeff_X, eq_comm]
include ok in
theorem seedChecked_finite (i : ℕ) :
    FiniteDimensional K (AdjoinRoot (seedCheckedPolynomial K test i)) :=
  (AdjoinRoot.powerBasis (seedChecked_irreducible K test ok i).ne_zero).finite
include ok in
theorem seedChecked_hit [CharZero K] (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ i, Nonempty (AdjoinRoot (seedCheckedPolynomial K test i) ≃ₐ[K] L) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  refine ⟨Encodable.encode (minpoly K x).coeff,?_⟩
  unfold seedCheckedPolynomial
  rw [seedPolynomial_hit,ite_eq_left ((ok _).mpr (minpoly.irreducible hint))]
  exact ⟨(adjoinRootEquivAdjoin K hint).trans ((IntermediateField.equivOfEq hx).trans
    IntermediateField.topEquiv)⟩
#print axioms seedChecked_finite
#print axioms seedChecked_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
