import AtlasStrat23Support

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K B T : Type} [Field K]

theorem chart_avoid_basic (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (s : MvPolynomial B K)
    (hs : rename Sum.inl s ∈ E) (x : (chartFamily E g).X) :
    (chartFamily E g).π x ∉ PrimeSpectrum.basicOpen s := by
  let y : PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) := x
  have zero : Ideal.Quotient.mk (chartIdeal E g)
      (rename (fun b : B => some (Sum.inl b)) s) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    apply Set.mem_insert_of_mem
    refine ⟨rename Sum.inl s,hs,?_⟩
    rw [rename_rename]
    rfl
  intro h
  apply h
  change Ideal.Quotient.mk (chartIdeal E g)
    (rename (fun b : B => some (Sum.inl b)) s) ∈ y.asIdeal
  rw [zero]
  exact y.asIdeal.zero_mem

#print axioms chart_avoid_basic
end Q473Plus.Effect.FiniteProof.Strat23Support
