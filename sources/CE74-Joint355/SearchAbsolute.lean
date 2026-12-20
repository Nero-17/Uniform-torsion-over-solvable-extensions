import Q473Plus.Effect.SeedIntegral
import Q473Plus.Effect.Integral

namespace Q473Plus.Effect.FiniteProof
open Polynomial IntermediateField Payload.GeometricFamily.Ranked.ChildTags

def absolutePolynomial (i : ℕ) : Polynomial ℤ :=
  AddMonoidAlgebra.ofCoeff ((Encodable.decode (α := ℕ →₀ ℤ) i).getD 0)

theorem absolutePolynomial_hit (p : Polynomial ℤ) :
    absolutePolynomial (Encodable.encode p.coeff) = p := by
  unfold absolutePolynomial
  rw [Encodable.encodek]
  rfl

def absoluteAccept (i : ℕ) : Bool := seedPrimeTest (absolutePolynomial i)

noncomputable def absoluteRational (i : ℕ) : Polynomial ℚ :=
  (absolutePolynomial i).map (algebraMap ℤ ℚ)

theorem absoluteAccept_spec (i : ℕ) :
    absoluteAccept i = true ↔ (absolutePolynomial i).Monic ∧ Irreducible (absoluteRational i) :=
  seedPrimeTest_spec _

noncomputable def absoluteNumberField (i : ℕ) (h : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
    NumberField (AdjoinRoot (absoluteRational i)) := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
  letI : FiniteDimensional ℚ (AdjoinRoot (absoluteRational i)) :=
    (AdjoinRoot.powerBasis ((absoluteAccept_spec i).mp h).2.ne_zero).finite
  exact NumberField.of_module_finite ℚ _

variable (L : Type) [Field L] [NumberField L]

theorem absoluteGenerator_hit (x : L) (hint : IsIntegral ℤ x) (hx : ℚ⟮x⟯ = ⊤) :
    ∃ i, absoluteAccept i = true ∧ absolutePolynomial i = minpoly ℤ x ∧
      absoluteRational i = minpoly ℚ x ∧ Nonempty (AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] L) := by
  have iQ : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral _
  let i := Encodable.encode (minpoly ℤ x).coeff
  have hZ : absolutePolynomial i = minpoly ℤ x := absolutePolynomial_hit _
  have hQ : absoluteRational i = minpoly ℚ x := by
    unfold absoluteRational
    rw [hZ, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
  refine ⟨i,(absoluteAccept_spec i).mpr ?_,hZ,hQ,?_⟩
  · rw [hZ,hQ]
    exact ⟨minpoly.monic hint,minpoly.irreducible iQ⟩
  · rw [hQ]
    exact ⟨(adjoinRootEquivAdjoin ℚ iQ).trans ((IntermediateField.equivOfEq hx).trans
      IntermediateField.topEquiv)⟩

theorem absoluteNumberField_hit :
    ∃ i, absoluteAccept i = true ∧ Nonempty (AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] L) := by
  obtain ⟨x,hint,hx⟩ := Q473.integral_primitive_element L
  obtain ⟨i,hi,_,_,e⟩ := absoluteGenerator_hit L x hint hx
  exact ⟨i,hi,e⟩

#print axioms absoluteNumberField
#print axioms absoluteGenerator_hit
#print axioms absoluteNumberField_hit
end Q473Plus.Effect.FiniteProof
