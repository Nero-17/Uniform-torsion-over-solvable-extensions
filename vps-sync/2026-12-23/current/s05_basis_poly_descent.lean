import Mathlib
import s05_basis_coeff_field
import s05_basis_normal_hull

namespace Q473.CE74.BasisPolyDescent

theorem finite_descent (K : Type*) {Ω I σ : Type*}
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [Finite I] (P : I → MvPolynomial σ Ω) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ Q : I → MvPolynomial σ L,
        (∀ i, MvPolynomial.map L.val.toRingHom (Q i) = P i) ∧
        ∀ g ∈ L.fixingSubgroup, ∀ i, MvPolynomial.map g.toRingHom (P i) = P i := by
  classical
  let S : I → Set Ω := fun i => ((P i).coeffs : Set Ω)
  obtain ⟨hfin, hcoeff⟩ := BasisCoeffField.finite_coefficients K S
    (fun i => (P i).coeffs.finite_toSet)
  let E := IntermediateField.adjoin K (⋃ i, S i)
  letI : FiniteDimensional K E := hfin
  obtain ⟨L, hEL, hL, hGal, _, hfix⟩ := BasisNormalHull.finite_galois_hull E
  have liftP (i : I) : ∃ q : MvPolynomial σ L,
      MvPolynomial.map L.val.toRingHom q = P i := by
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := L.val.toRingHom) (x := P i)).mpr ?_
    intro x hx
    exact ⟨⟨x, hEL (hcoeff i hx)⟩, rfl⟩
  choose Q hQ using liftP
  refine ⟨L, hL, hGal, Q, hQ, ?_⟩
  intro g hg i
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_map]
  change g ((P i).coeff d) = (P i).coeff d
  apply hfix g hg
  by_cases hd : (P i).coeff d = 0
  · rw [hd]
    exact E.zero_mem
  · exact hcoeff i (MvPolynomial.coeff_mem_coeffs d hd)

end Q473.CE74.BasisPolyDescent
