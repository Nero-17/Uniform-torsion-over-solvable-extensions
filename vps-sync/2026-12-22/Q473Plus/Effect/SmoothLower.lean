import Q473Plus.Effect.AffineDimension
namespace Q473Plus.Effect.Payload
theorem smooth_minimal_lower (E B : Type) [Field E] [CommRing B] [Algebra E B] {n : ℕ}
    (h : RingHom.IsStandardSmoothOfRelativeDimension n (algebraMap E B)) :
    ∀ q ∈ minimalPrimes B, (n : WithBot ENat) ≤ ringKrullDim (B ⧸ q) := by
  intro q hq
  have pq : q.IsPrime := hq.1.1
  have sm : Algebra.Smooth E B := RingHom.smooth_algebraMap.mp (h.isStandardSmooth n _).smooth
  obtain ⟨g,hg,et⟩ := h.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin n) E
  let : Algebra P B := g.toAlgebra
  have etale : Algebra.Etale P B := RingHom.etale_algebraMap.mp et
  have flat : Module.Flat P B := inferInstance
  let f : P →ₐ[E] B := ⟨g,fun x => DFunLike.congr_fun hg x⟩
  let u := (Ideal.Quotient.mkₐ E q).comp f
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro x hx
    change Ideal.Quotient.mk q (g x) = 0 at hx
    by_contra ne
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes ((Ideal.Quotient.eq_zero_iff_mem).mp hx) hq
    rw [mem_nonZeroDivisors_iff_right]
    intro b hb
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_of_ne_zero ne)
    change x • b = x • (0 : B)
    rw [smul_zero,Algebra.smul_def,mul_comm]
    exact hb
  obtain ⟨d,dim,tr⟩ := affine_dimension E (B ⧸ q)
  have bd := trdeg_le_of_injective u inj
  unfold P at bd
  rw [MvPolynomial.trdeg_of_isDomain,tr] at bd
  have nd : n ≤ d := by simpa using bd
  rw [dim]
  exact_mod_cast nd
#print axioms smooth_minimal_lower
open PrimeSpectrum in
theorem smooth_component_lower (E B : Type) [Field E] [CommRing B] [Algebra E B] {n : ℕ}
    (h : RingHom.IsStandardSmoothOfRelativeDimension n (algebraMap E B)) :
    ∀ V ∈ irreducibleComponents (PrimeSpectrum B), (n : WithBot ENat) ≤ topologicalKrullDim ↥V := by
  rw [← zeroLocus_minimalPrimes B]
  rintro _ ⟨q,hq,rfl⟩
  change _ ≤ topologicalKrullDim ↥(zeroLocus (q : Set B))
  have low := smooth_minimal_lower E B h q hq
  rw [← topologicalKrullDim_eq_ringKrullDim] at low
  have ran : Set.range (comap (Ideal.Quotient.mk q)) = zeroLocus (q : Set B) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  rw [← ran]
  exact low.trans (isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk q)
    Ideal.Quotient.mk_surjective).isEmbedding.toHomeomorph.isInducing.topologicalKrullDim_le
#print axioms smooth_component_lower
end Q473Plus.Effect.Payload
