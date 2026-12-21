import Q473HilbertPrincipalSurjective
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
variable {K B T : Type} [Field K]

theorem hilbertPrincipalEquation473 (E : List (MvPolynomial (B ⊕ T) K))
    (g h : MvPolynomial (B ⊕ T) K) (mem : h * g - 1 ∈ E) :
    Function.Surjective ((Ideal.Quotient.mk (chartIdeal E g)).comp
      (rename (some : B ⊕ T → Option (B ⊕ T))).toRingHom) := by
  apply hilbertPrincipalSurjective473 E g h
  have hm : rename some (h * g - 1) ∈ chartIdeal E g :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨_, mem, rfl⟩)
  have hz : Ideal.Quotient.mk (chartIdeal E g) (rename some (h * g - 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub, map_mul, map_one, map_sub, map_mul, map_one] at hz
  exact sub_eq_zero.mp hz

#print axioms hilbertPrincipalEquation473
end Q473Plus.Effect.FiniteProof.Strat23Support
