import Q473Plus.Effect.SliceRepresentative
import Q473Plus.Effect.ChartFormulaHom
import Q473Plus.Effect.ConeQuery
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {r : ℕ}

theorem slice_radical (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (J : Ideal (MvPolynomial (Fin r) Ω)) (j : Fin r)
    (rad : P.IsRadical) (hj : Ideal.Quotient.mk J (X j) = 1)
    (slice : ∀ u ∈ zeroLocus Ω P, u (0,j) ≠ 0 →
      (fun i => u (0,i) / u (0,j)) ∈ zeroLocus Ω J)
    (lift : ∀ n (g : MvPolynomial (Fin 1 × Fin r) Ω), g ∈ P →
      g.IsHomogeneous n → MvPolynomial.rename Prod.snd g ∈ J) : J.IsRadical := by
  classical
  rintro f ⟨n,hf⟩
  obtain ⟨d,g,hg,eq⟩ := slice_representative J j hj f
  have hgJ : g ^ n ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_pow,eq,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  let h := MvPolynomial.rename (fun i => ((0 : Fin 1),i)) g
  have hh : h.IsHomogeneous d := by
    unfold h
    rw [g.as_sum,map_sum]
    apply IsHomogeneous.sum
    intro e he
    rw [monomial_eq,map_mul,rename_C]
    apply IsHomogeneous.C_mul
    rw [Finsupp.prod,map_prod]
    simp only [map_pow,rename_X]
    have deg : ∑ i ∈ e.support, e i = d := by
      have he' := hg (mem_support_iff.mp he)
      simpa [Finsupp.weight,Finsupp.linearCombination_apply,Finsupp.sum] using he'
    rw [← deg]
    apply IsHomogeneous.prod _ _ (fun i => e i)
    intro i _
    simpa using (isHomogeneous_X Ω ((0 : Fin 1),i)).pow (e i)
  have mem : X (0,j) * h ∈ P := by
    rw [← rad.radical,← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
    intro u hu
    rw [map_mul,aeval_X]
    by_cases he : u (0,j) = 0
    · rw [he,zero_mul]
    have zero := slice u hu he (g^n) hgJ
    rw [map_pow] at zero
    have hz := eq_zero_of_pow_eq_zero zero
    apply mul_eq_zero.mpr
    right
    apply (Payload.homogeneous_ratio_zero (algebraMap Ω Ω) u (0,j) he hh).mp
    change aeval (fun i => u i / u (0,j)) h = 0
    unfold h
    rw [aeval_rename]
    exact hz
  have hmem := lift _ _ mem ((isHomogeneous_X Ω (0,j)).mul hh)
  rw [map_mul,rename_X] at hmem
  have back : MvPolynomial.rename Prod.snd h = g := by
    unfold h
    rw [rename_rename]
    exact rename_id_apply g
  rw [back,← Ideal.Quotient.eq_zero_iff_mem,map_mul,hj,one_mul,eq] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
end Q473Plus.Effect.Atlas.Query
