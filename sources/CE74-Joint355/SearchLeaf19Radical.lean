import Q473Plus.Effect.FiniteClosedChart
import Q473Plus.Effect.ChartRelation

namespace Q473Plus.Effect.FiniteProof.Leaf19
open MvPolynomial
variable {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [Finite I]

theorem finite_dim_of_points (A : Set (MvPolynomial I Ω))
    (fin : Finite {x : I → Ω // ∀ p ∈ A, aeval x p = 0}) :
    Ring.KrullDimLE 0 (MvPolynomial I Ω ⧸ Ideal.span A) := by
  classical
  letI := Fintype.ofFinite I
  let S := {x : I → Ω // ∀ p ∈ A, aeval x p = 0}
  letI : Finite S := fin
  letI := Fintype.ofFinite S
  let ev := fun x : S => (aeval (R := Ω) x.val).toRingHom
  let B := Ideal.span A
  have aux (P : Ideal (MvPolynomial I Ω)) (hp : P.IsPrime) (hB : B ≤ P) :
      ∃ x : S, P = RingHom.ker (ev x) := by
    have hh : ∃ x : S, RingHom.ker (ev x) ≤ P := by
      by_contra! h
      choose g hg using fun x => Set.not_subset.mp
        (show ¬ (↑(RingHom.ker (ev x)) : Set (MvPolynomial I Ω)) ⊆ ↑P from h x)
      have rad : (∏ x : S, g x) ∈ B.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
        apply mem_vanishingIdeal_iff.mpr
        intro y hy
        let x : S := ⟨y,fun p hp => mem_zeroLocus_iff.mp hy p (Ideal.subset_span hp)⟩
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ x) ((hg x).1 : ev x (g x) = 0)
      have mem : (∏ x : S, g x) ∈ P := hp.isRadical (Ideal.radical_mono hB rad)
      obtain ⟨x,_,hx⟩ := (hp.prod_mem_iff).mp mem
      exact (hg x).2 hx
    obtain ⟨x,hx⟩ := hh
    have surj : Function.Surjective (ev x) := fun z => ⟨C z,by simp [ev]⟩
    have max : (RingHom.ker (ev x)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ surj
    exact ⟨x,(max.eq_of_le hp.ne_top hx).symm⟩
  have f : (PrimeSpectrum.zeroLocus (B : Set (MvPolynomial I Ω))).Finite := by
    let U := ↥(PrimeSpectrum.zeroLocus (B : Set (MvPolynomial I Ω)))
    choose pick hpick using fun q : U => aux q.val.asIdeal q.val.isPrime q.property
    have inj : Function.Injective pick := by
      intro p q he
      apply Subtype.ext
      apply PrimeSpectrum.ext
      rw [hpick p,hpick q,he]
    exact Set.finite_coe_iff.mp (Finite.of_injective pick inj)
  exact (Module.finite_iff_krullDimLE_zero Ω _).mp
    (Payload.GeometricFamily.Ranked.BoxChart.finite_closed_quotient Ω _ B f)

#print axioms finite_dim_of_points
end Q473Plus.Effect.FiniteProof.Leaf19
