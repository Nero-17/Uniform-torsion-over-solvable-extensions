import Q473StrataLiftS
import Q473StrataChartLiveV8

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartDenseLivePrefixDrop21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (p : Good (chartFamily E g))
    (U : Set (PrimeSpectrum (MvPolynomial B K))) (D : Set (chartFamily E g).X)
    (hU : IsOpen U) (hD : IsOpen D)
    (hop : IsOpenMap (fun x : ↥((chartFamily E g).π ⁻¹' U) =>
      (⟨(chartFamily E g).π x.val, x.property⟩ : U)))
    (dense : Dense (chartFamily E g).base) (ne : U.Nonempty) (dn : D.Nonempty)
    (r : ℕ) (dim : ∀ b ∈ U, topologicalKrullDim ↥((chartFamily E g).π ⁻¹' {b}) ≤ r) :
    ∃ η : (chartFamily E g).X, η ∈ D ∧ ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g) (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (∀ b ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))),
        b ∈ U ∧ (∃ x ∈ D, (chartFamily E g).π x = b) ∧
        topologicalKrullDim ↥((chartFamily E g).π ⁻¹' {b}) ≤ r) ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
          (Strat22.size (chartFamily E g)).2) := by
  obtain ⟨x,hx⟩ := chartDenseOpenHit21 E g U hU dense ne
  letI : IrreducibleSpace (chartFamily E g).X :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum
      (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)))
  have pre : IsOpen ((chartFamily E g).π ⁻¹' U) := hU.preimage (chartFamily E g).π.continuous
  obtain ⟨y,hy⟩ := dn
  obtain ⟨η, _, hd, hu⟩ := isPreirreducible_univ D ((chartFamily E g).π ⁻¹' U)
    hD pre ⟨y, Set.mem_univ _, hy⟩ ⟨x, Set.mem_univ _, hx⟩
  exact ⟨η, hd, chartLivePrefixDrop21 E g p U D hU hD hop η hd hu r dim⟩
#print axioms chartDenseLivePrefixDrop21
end Q473Plus.Effect.FiniteProof.Strat23Support

