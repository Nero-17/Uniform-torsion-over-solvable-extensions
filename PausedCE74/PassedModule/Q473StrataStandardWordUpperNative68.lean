import Q473StrataQuotientWordGrowthNative64
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]

theorem standardWordUpperNative68 (I : Ideal (MvPolynomial σ K)) (m : ι → σ →₀ ℕ) (d : ℕ)
    (rep : ∀ w : List σ, w.length ≤ d → ∃ p : MvPolynomial σ K,
      Ideal.Quotient.mk I p = (w.map (fun i => Ideal.Quotient.mk I (X i))).prod ∧
      ∀ e, p.coeff e ≠ 0 → (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e) :
    Module.finrank K ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) d) ≤
      Nat.card {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} := by
  classical
  let E := {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e}
  obtain ⟨g⟩ := standardCodeNative44 m d
  letI : Finite E := Finite.of_injective g g.injective
  letI := Fintype.ofFinite E
  let q := Ideal.Quotient.mkₐ K I
  let F : (E → K) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
    { toFun := fun c => ∑ e : E, c e • q (monomial e.val 1)
      map_add' := by intro a b; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum,mul_smul] }
  have sub : wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) d ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro a ⟨w,hw,rfl⟩
    obtain ⟨p,he,hs⟩ := rep w hw
    refine ⟨fun e => p.coeff e.val,?_⟩
    have eq : ∑ e : E, p.coeff e.val • monomial e.val (1 : K) = p := by
      ext n
      by_cases h : (∀ x, n x ≤ d) ∧ ∀ i, ¬ m i ≤ n
      · let e : E := ⟨n,h⟩
        change (∑ a : E, p.coeff a.val • monomial a.val (1 : K)).coeff e.val = p.coeff e.val
        simp [coeff_sum,coeff_monomial,Subtype.val_inj]
      · have hn : p.coeff n = 0 := Classical.byContradiction fun hh => h (hs n hh)
        rw [hn,coeff_sum]
        apply Finset.sum_eq_zero
        intro a _
        have ne : a.val ≠ n := fun ha => h (ha ▸ a.property)
        simp [coeff_monomial,ne,Ne.symm ne]
    rw [← he]
    change F (fun e => p.coeff e.val) = q p
    simpa [F] using congrArg q eq
  refine (Submodule.finrank_mono sub).trans ((LinearMap.finrank_range_le F).trans ?_)
  change Module.finrank K (E → K) ≤ Nat.card E
  rw [Module.finrank_pi,Nat.card_eq_fintype_card]

#print axioms standardWordUpperNative68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

