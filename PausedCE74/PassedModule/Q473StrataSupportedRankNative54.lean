import Q473StrataQuotientFilterNative50
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem supportedRankNative54 {σ K : Type*} [Field K]
    (A : Set (σ →₀ ℕ)) [Finite ↥A] (S : Submodule K (MvPolynomial σ K))
    (supp : ∀ p ∈ S, ∀ n, p.coeff n ≠ 0 → n ∈ A)
    (mono : ∀ a : ↥A, ∀ c : K, monomial a.val c ∈ S) :
    Module.finrank K ↥S = Nat.card ↥A := by
  classical
  letI := Fintype.ofFinite ↥A
  let f : S →ₗ[K] (↥A → K) :=
    { toFun := fun p e => p.val.coeff e.val
      map_add' := by
        intro p q
        funext e
        simp
      map_smul' := by
        intro c p
        funext e
        simp }
  have bij : Function.Bijective f := by
    constructor
    · intro p q h
      apply Subtype.ext
      ext e
      by_cases he : e ∈ A
      · exact congrFun h ⟨e,he⟩
      · have hp : p.val.coeff e = 0 := by
          by_contra hn
          exact he (supp p.val p.property e hn)
        have hq : q.val.coeff e = 0 := by
          by_contra hn
          exact he (supp q.val q.property e hn)
        exact hp.trans hq.symm
    · intro v
      refine ⟨⟨∑ a : ↥A, monomial a.val (v a), S.sum_mem (fun a _ => mono a (v a))⟩,?_⟩
      funext b
      change (∑ a : ↥A, monomial a.val (v a)).coeff b.val = v b
      simp [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Subtype.val_inj]
  rw [(LinearEquiv.ofBijective f bij).finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

theorem quotientSupportedNative54 {σ ι K : Type*} [Field K]
    (m : ι → σ →₀ ℕ) (I : Ideal (MvPolynomial σ K))
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (P S : Submodule K (MvPolynomial σ K)) (hle : S ≤ P)
    (A : Set (σ →₀ ℕ)) [Finite ↥A]
    (supp : ∀ p ∈ S, ∀ n, p.coeff n ≠ 0 → n ∈ A)
    (mono : ∀ a : ↥A, ∀ c : K, monomial a.val c ∈ S)
    (std : ∀ n ∈ A, ∀ i, ¬ m i ≤ n)
    (rep : ∀ p ∈ P, ∃ s ∈ S, Ideal.Quotient.mk I s = Ideal.Quotient.mk I p) :
    Module.finrank K ↥(P.map (Ideal.Quotient.mkₐ K I).toLinearMap) = Nat.card ↥A := by
  exact (quotientFilterNative50 m I ctrl P S hle
    (fun p hp n hn => std n (supp p hp n hn)) rep).trans (supportedRankNative54 A S supp mono)

#print axioms quotientSupportedNative54
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
