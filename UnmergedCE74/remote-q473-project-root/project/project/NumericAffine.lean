import NumericChartData
import Q473Plus.Effect.AffineFiniteGenerators
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas PrimeSpectrum
set_option backward.isDefEq.respectTransparency false in
theorem numericAffine {K : Type} [Field K] {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType t]
    (U : T.Opens) (aff : IsAffineOpen U) (Z : Set T) (cl : IsClosed Z) :
    ∃ n m : ℕ, ∃ g : Fin m → Formula K (Fin n),
      ∃ a : ↥(Spec Γ(T,U)) → PrimeSpectrum (MvPolynomial (Fin n) K),
      Function.Injective a ∧
      zeroLocus (Atlas.Query.equations id g : Set (MvPolynomial (Fin n) K)) =
        a '' (aff.fromSpec ⁻¹' Z) := by
  letI := (baseRing t U).toAlgebra
  have ft : Algebra.FiniteType K Γ(T,U) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (t.finiteType_appLE (isAffineOpen_top _) aff le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of K)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2)
  haveI := Algebra.FiniteType.isNoetherianRing K Γ(T,U)
  obtain ⟨n,x,full⟩ := affine_finite_generators t U aff
  let q := (MvPolynomial.aeval (R := K) x).toRingHom
  have onto : Function.Surjective q := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro r
    have h : r ∈ (MvPolynomial.aeval (R := K) x).range := by rw [full]; trivial
    exact h
  let F : Set (PrimeSpectrum Γ(T,U)) := aff.fromSpec ⁻¹' Z
  have hF : IsClosed F := cl.preimage aff.fromSpec.continuous
  obtain ⟨m,g,hg⟩ := numericChartData q onto Fᶜ hF.isOpen_compl
  rw [compl_compl] at hg
  exact ⟨n,m,g,PrimeSpectrum.comap q,comap_injective_of_surjective q onto,hg⟩
end Q473Plus.Effect.Payload
