import Q473StrataNormalizationRankNative58
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem upperBoxNative62 {K A κ : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype κ] {n : ℕ} (d : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (u : κ → A) (W : Submodule K A)
    (rep : ∀ w : W, ∃ c : κ → MvPolynomial (Fin n) K,
      w.val = ∑ i, g (c i) * u i ∧ ∀ i, (c i).totalDegree ≤ d) :
    Module.finrank K ↥W ≤ Fintype.card κ * (d+1)^n := by
  classical
  let v := fun e : Fin n → Fin (d+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  let φ : ((Fin n → Fin (d+1)) → K) →ₗ[K] A :=
    { toFun := fun b => ∑ e, b e • g (monomial (v e) 1)
      map_add' := by intro a b; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum,mul_smul] }
  have hv : Function.Injective v := by
    intro e f h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    funext i
    exact Fin.ext (congrFun he i)
  have lift (p : MvPolynomial (Fin n) K) (hp : p.totalDegree ≤ d) :
      φ (fun e => p.coeff (v e)) = g p := by
    have eq : ∑ e, p.coeff (v e) • monomial (v e) (1 : K) = p := by
      ext m
      by_cases h : ∃ e, v e = m
      · obtain ⟨e,rfl⟩ := h
        simp [coeff_sum,coeff_monomial,hv.eq_iff]
      · have hn : p.coeff m = 0 := by
          by_contra hne
          have hs := mem_support_iff.mpr hne
          apply h
          refine ⟨fun i => ⟨m i,Nat.lt_succ_of_le ?_⟩,?_⟩
          · exact (MvPolynomial.le_degreeOf_of_mem_support i hs).trans
              ((MvPolynomial.degreeOf_le_totalDegree p i).trans hp)
          · simp [v]
        rw [hn,coeff_sum]
        exact Finset.sum_eq_zero fun e _ => by
          have ne : v e ≠ m := fun he => h ⟨e,he⟩
          simp [coeff_monomial,ne,Ne.symm ne]
    simpa [φ] using congrArg g eq
  have hw : ∀ w : W, ∃ b : κ → ((Fin n → Fin (d+1)) → K), ∑ i, u i * φ (b i) = w.val := by
    intro w
    obtain ⟨c,hc,hd⟩ := rep w
    refine ⟨fun i e => (c i).coeff (v e),?_⟩
    rw [hc]
    exact Finset.sum_congr rfl fun i _ => by rw [lift _ (hd i),mul_comm]
  simpa [Module.finrank_pi,Fintype.card_fun] using normalizationUpperNative58 u φ W hw

#print axioms upperBoxNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
