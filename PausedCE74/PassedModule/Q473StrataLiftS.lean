import Q473StrataLiftR
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartOpenHit21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (hit : (V ∩ (chartFamily E g).base).Nonempty) :
    ∃ η : (chartFamily E g).X, (chartFamily E g).π η ∈ V := by
  obtain ⟨b, hb, hcl⟩ := hit
  change b ∈ closure (Set.range (chartFamily E g).π) at hcl
  obtain ⟨_, hv, η, rfl⟩ := mem_closure_iff.mp hcl V op hb
  exact ⟨η, hv⟩

theorem chartDenseOpenHit21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (dense : Dense (chartFamily E g).base) (ne : V.Nonempty) :
    ∃ η : (chartFamily E g).X, (chartFamily E g).π η ∈ V := by
  obtain ⟨b, hb⟩ := ne
  exact chartOpenHit21 E g V op (mem_closure_iff.mp (dense b) V op hb)
#print axioms chartDenseOpenHit21
end Q473Plus.Effect.FiniteProof.Strat23Support
