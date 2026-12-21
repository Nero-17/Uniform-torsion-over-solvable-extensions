import Q473StrataLiftR
import Q473StrataInterfacesSingle
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem chartProjectionPrincipalDrop21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (η : (chartFamily E g).X) (hb : (chartFamily E g).π η ∈ V) (p : Good (chartFamily E g)) :
    ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  obtain ⟨s, nz, mem, sub⟩ := chartProjectionPrincipal21 E g V op η hb
  exact ⟨s, nz, mem, sub, chart_selected_single_prefix_drop21 E g s nz p⟩
#print axioms chartProjectionPrincipalDrop21
end Q473Plus.Effect.FiniteProof.Strat23Support