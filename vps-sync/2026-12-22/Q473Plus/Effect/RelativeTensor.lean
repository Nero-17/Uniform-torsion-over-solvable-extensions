import Mathlib
namespace Q473Plus.Dominance
open Polynomial IntermediateField TensorProduct
set_option maxHeartbeats 1600000
variable {L E : Type} [Field L] [Field E] [Algebra L E]
theorem relative_minpoly_degree
    (closed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E))
    {M : Type} [Field M] [Algebra L M] [Algebra E M] [IsScalarTower L E M]
    (x : M) (hx : IsIntegral L x) :
    (minpoly E x).natDegree = (minpoly L x).natDegree := by
  have hi : IsIntegral E x := hx.tower_top
  have dv := minpoly.dvd_map_of_isScalarTower L E x
  have lifts : minpoly E x ∈ Polynomial.lifts (algebraMap L E) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => closed _
      (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx) (minpoly.monic hi) dv i).isAlgebraic
  obtain ⟨p,hp⟩ := lifts
  change Polynomial.map (algebraMap L E) p = minpoly E x at hp
  have hp0 : p ≠ 0 := by
    intro h; rw [h,Polynomial.map_zero] at hp; exact minpoly.ne_zero hi hp.symm
  have hp' : aeval x p = 0 := by
    rw [← Polynomial.aeval_map_algebraMap E, hp, minpoly.aeval]
  apply le_antisymm
  · simpa using Polynomial.natDegree_le_of_dvd dv
      (show (minpoly L x).map (algebraMap L E) ≠ 0 from ((minpoly.monic hx).map _).ne_zero)
  · rw [← hp, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L x hp') hp0

theorem relative_tensor [CharZero L]
    (closed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E)) :
    IsDomain (E ⊗[L] AlgebraicClosure L) := by
  let M := AlgebraicClosure E
  let j := IsScalarTower.toAlgHom L E M
  let f : AlgebraicClosure L →ₐ[L] M := IsAlgClosed.lift
  apply Subalgebra.LinearDisjoint.isDomain_of_injective j.injective f.injective
  apply Subalgebra.LinearDisjoint.symm
  have alg : Algebra.IsIntegral L f.range := f.range.isIntegral_iff.mpr (by
    rintro _ ⟨x,rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := L) x).map f)
  apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left
  intro A _ fin
  let B := Algebra.IsAlgebraic.toIntermediateField A
  have : FiniteDimensional L B := fin
  change B.toSubalgebra.LinearDisjoint (IsScalarTower.toAlgHom L E M).range
  exact (IntermediateField.linearDisjoint_iff (A := B) (L := E)).mp (by
    let b := Field.powerBasisOfFiniteOfSeparable L B
    apply IntermediateField.LinearDisjoint.of_basis_left b.basis
    let x := B.val b.gen
    have ix : IsIntegral L x := (IsIntegral.of_finite L b.gen).map B.val
    have he : (minpoly E x).natDegree = b.dim := by
      rw [relative_minpoly_degree closed x ix]
      exact (congrArg Polynomial.natDegree (minpoly.algHom_eq B.val B.val.injective b.gen)).trans
        b.natDegree_minpoly
    have lin : LinearIndependent E (fun i : Fin b.dim => x ^ i.val) := by
      rw [← he]
      exact linearIndependent_pow x
    convert lin using 1
    funext i
    simp [b.basis_eq_pow,x])
#print axioms relative_tensor
end Q473Plus.Dominance
