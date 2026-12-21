import Q473StrataQuotientWordGrowthNative64
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]
theorem wordListNative68 {σ : Type*} (m : σ →₀ ℕ) :
    ∃ w : List (σ), w.length = m.sum (fun _ n => n) ∧
      (w.map (MvPolynomial.X (R := K))).prod = monomial m 1 := by
  classical
  induction m using Finsupp.induction with
  | zero => exact ⟨[],by simp,by simp⟩
  | single_add i n m hi hn ih =>
    obtain ⟨w,hw,hp⟩ := ih
    refine ⟨List.replicate n i ++ w,?_,?_⟩
    · rw [List.length_append,List.length_replicate,hw,
        Finsupp.sum_add_index (by simp) (by intros; rfl)]
      simp
    · rw [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,hp,
        MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul]
      simp

theorem quotientWordNative68 (I : Ideal (MvPolynomial σ K)) (m : σ →₀ ℕ)
    (d : ℕ) (hm : ∀ i, m i ≤ d) :
    Ideal.Quotient.mk I (monomial m 1) ∈
      wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) (Fintype.card σ * d) := by
  classical
  obtain ⟨w,hw,hp⟩ := wordListNative68 (K := K) m
  apply Submodule.subset_span
  refine ⟨w,?_,?_⟩
  · rw [hw]
    calc
      m.sum (fun _ n => n) = ∑ i ∈ m.support, m i := rfl
      _ ≤ ∑ _i ∈ m.support, d := Finset.sum_le_sum (fun i _ => hm i)
      _ = m.support.card * d := by simp
      _ ≤ Fintype.card σ * d := Nat.mul_le_mul_right d (Finset.card_le_univ _)
  · rw [← hp,map_list_prod,List.map_map]
    rfl

theorem standardWordLowerNative68 (I : Ideal (MvPolynomial σ K)) (m : ι → σ →₀ ℕ)
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n) (d : ℕ) :
    Nat.card {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} ≤
      Module.finrank K ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) (Fintype.card σ*d)) := by
  classical
  let E := {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e}
  obtain ⟨g⟩ := standardCodeNative44 m d
  letI : Finite E := Finite.of_injective g g.injective
  letI := Fintype.ofFinite E
  let q := Ideal.Quotient.mkₐ K I
  let W := wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) (Fintype.card σ*d)
  letI : FiniteDimensional K ↥W := wordFiniteNative64 K _ _
  let v : E → W := fun e => ⟨q (monomial e.val 1),quotientWordNative68 I e.val d e.property.1⟩
  have hli : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h e
    let p : MvPolynomial σ K := ∑ a : E, c a • monomial a.val 1
    have hmem : p ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q p = 0
      simpa [p,v,Submodule.coe_sum] using congrArg Subtype.val h
    have hz : p = 0 := by
      by_contra hn
      obtain ⟨n,hcn,j,hj⟩ := ctrl _ hmem hn
      apply hcn
      unfold p
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro a _
      have ne : a.val ≠ n := fun ha => a.property.2 j (ha.symm ▸ hj)
      simp [coeff_monomial,ne,Ne.symm ne]
    have he := congrArg (fun r : MvPolynomial σ K => r.coeff e.val) hz
    simpa [p,coeff_sum,coeff_monomial,Subtype.val_inj] using he
  change Nat.card E ≤ Module.finrank K ↥W
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

#print axioms standardWordLowerNative68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
