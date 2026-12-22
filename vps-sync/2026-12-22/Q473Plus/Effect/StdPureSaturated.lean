import Q473Plus.Effect.StdPureMove

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

private theorem coordinate_quotient_dimension {J Ω : Type} [Field Ω]
    (P : Ideal (MvPolynomial J Ω)) [P.IsPrime] (h : ∀ j, X j ∈ P) :
    ringKrullDim (MvPolynomial J Ω ⧸ P) = 0 := by
  let φ : Ω →+* MvPolynomial J Ω ⧸ P := (Ideal.Quotient.mk P).comp C
  have surj : Function.Surjective φ := by
    intro x
    have sur : Function.Surjective (Ideal.Quotient.mk P) := Ideal.Quotient.mk_surjective
    obtain ⟨f,rfl⟩ := sur x
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨a,rfl⟩
    | add f g hf hg =>
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
    | mul_X f i _ =>
      have hz : Ideal.Quotient.mk P (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
      exact ⟨0,by rw [map_zero,map_mul,hz,mul_zero]⟩
  have e := RingEquiv.ofBijective φ ⟨φ.injective,surj⟩
  exact (ringKrullDim_eq_of_ringEquiv e).symm.trans
    (ringKrullDim_eq_zero_of_isField (Field.toIsField Ω))

theorem pureCone_saturated {r a : ℕ} {Ω : Type} [Field Ω]
    (U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (h : pureCone U a)
    (ha : 0 < a) (rad : U.IsRadical) (f : MvPolynomial (Fin 1 × Fin r) Ω)
    (local_mem : ∀ j, ∃ n : ℕ, X j ^ n * f ∈ U) : f ∈ U := by
  have at_min (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (hp : P ∈ U.minimalPrimes) :
      f ∈ P := by
    haveI : P.IsPrime := hp.1.1
    by_contra hf
    have allX (j : Fin 1 × Fin r) : X j ∈ P := by
      obtain ⟨n,hn⟩ := local_mem j
      exact hp.1.1.mem_of_pow_mem n ((hp.1.1.mem_or_mem (hp.1.2 hn)).resolve_right hf)
    have dim := (h P hp).symm.trans (coordinate_quotient_dimension P allX)
    exact (Nat.cast_ne_zero.mpr ha.ne') dim
  rw [← rad.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro P hp
  haveI : P.IsPrime := hp.2
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le hp.1
  exact hQP (at_min Q hQ)

end Q473Plus.Effect.Atlas.Query

