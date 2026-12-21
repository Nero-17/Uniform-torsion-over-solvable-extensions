import Q473StrataLiftP
namespace Q473Plus.Effect.FiniteProof.Strat22
open Topology MvPolynomial
theorem principalPolynomialProjection21 {K B T Y : Type} [Field K] [TopologicalSpace Y]
    (I : Ideal (MvPolynomial B K)) (J : Ideal (MvPolynomial (Option (B ⊕ T)) K))
    (base : Y → PrimeSpectrum (MvPolynomial B K ⧸ I)) (emb : IsInducing base)
    (V : Set Y) (op : IsOpen V) (b : Y) (hb : b ∈ V)
    (η : PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ J))
    (aboveBase : PrimeSpectrum.comap (Ideal.Quotient.mk I) (base b) =
      PrimeSpectrum.comap ((Ideal.Quotient.mk J).comp
        (rename (fun i : B => (some (Sum.inl i) : Option (B ⊕ T)))).toRingHom) η) :
    ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk J (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      Ideal.Quotient.mk I s ∉ (base b).asIdeal ∧
      base ⁻¹' (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I s) :
        Set (PrimeSpectrum (MvPolynomial B K ⧸ I))) ⊆ V := by
  obtain ⟨r, hr, sub⟩ := principalInsideImage21 base emb V op b hb
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective r
  subst r
  refine ⟨s, ?_, hr, sub⟩
  intro hz
  apply hr
  change s ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk I) (base b)).asIdeal
  rw [aboveBase]
  change Ideal.Quotient.mk J (rename (fun i : B => some (Sum.inl i)) s) ∈ η.asIdeal
  rw [hz]
  exact Ideal.zero_mem _
#print axioms principalPolynomialProjection21
end Q473Plus.Effect.FiniteProof.Strat22
