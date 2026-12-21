import Q473StrataProjectionDrop
import Q473StrataPrefixImmersion
import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartProjectionSmaller21 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (η : (chartFamily E g).X) (hb : (chartFamily E g).π η ∈ V)
    (a : Ranked K) (e : a.family = chartFamily E g) (ha : AtlasLocal a) :
    ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        ∃ b : Smaller Ranked.rank a,
          b.val.family = chartFamily (rename Sum.inl s :: E) g ∧ AtlasLocal b.val) := by
  have p : Good (chartFamily E g) := ⟨a,e,ha⟩
  obtain ⟨s,nz,mem,sub,drop⟩ := chartProjectionPrincipalDrop21 E g V op η hb p
  refine ⟨s,nz,mem,sub,?_⟩
  intro c
  obtain ⟨b,eb,t,eq⟩ := Strat22.attained c
  obtain ⟨i,j⟩ := Strat22.least a e ha
  have smallerRank : Prod.Lex (· < ·) (· < ·) b.rank a.rank := by
    rw [eq]
    exact rankDrops (le_trans (selectedPrefixImmersion21 E g s p c).1 i)
      (lt_of_lt_of_le (drop c) j)
  exact ⟨⟨b,smallerRank⟩,eb,t⟩

#print axioms chartProjectionSmaller21
end Q473Plus.Effect.FiniteProof.Strat23Support
