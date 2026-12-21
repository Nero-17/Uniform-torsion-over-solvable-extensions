import Mathlib
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
theorem mainChartAlgebra136 {K : Type} [Field K] {R : CommRingCat.{0}}
    (p : Spec R ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    ∃ a : Algebra K R, letI := a;
      p = Spec.algebraMap K R ∧ ∃ n : ℕ, ∃ E : List (MvPolynomial (Fin n) K),
        Nonempty (R ≃ₐ[K] (MvPolynomial (Fin n) K ⧸ Ideal.span {q | q ∈ E})) := by
  classical
  obtain ⟨φ, rfl : Spec.map φ = p⟩ := Spec.homEquiv.symm.surjective p
  have ft : RingHom.FiniteType φ.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  letI := φ.hom.toAlgebra
  letI : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp ft
  refine ⟨φ.hom.toAlgebra, rfl, ?_⟩
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := R)
  let x : Fin s.card → R := fun i => (s.equivFin.symm i).val
  have hr : Set.range x = (s : Set R) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).property
    · intro ha
      exact ⟨s.equivFin ⟨a,ha⟩, by simp [x]⟩
  have full : Algebra.adjoin K (Set.range x) = ⊤ := by rw [hr]; exact hs
  have onto : Function.Surjective (aeval (R := K) x) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro y
    change y ∈ (aeval (R := K) x).range
    rw [full]
    trivial
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := K) x).toRingHom)
  refine ⟨s.card, E.toList, ?_⟩
  have eq : {q | q ∈ E.toList} = (E : Set (MvPolynomial (Fin s.card) K)) := by
    ext q
    simp
  rw [eq, hE]
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective onto).symm⟩
#print axioms mainChartAlgebra136
end Q473Plus.Effect.FiniteProof
