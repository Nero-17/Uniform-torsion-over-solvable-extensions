import Q473StrataStandardRankNative33
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem standardRepresentativesNative38 {σ ι K : Type*} [Field K]
    (m : ι → σ →₀ ℕ) (I : Ideal (MvPolynomial σ K))
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (p q : MvPolynomial σ K)
    (hp : ∀ n, p.coeff n ≠ 0 → ∀ i, ¬ m i ≤ n)
    (hq : ∀ n, q.coeff n ≠ 0 → ∀ i, ¬ m i ≤ n)
    (eq : Ideal.Quotient.mk I p = Ideal.Quotient.mk I q) : p = q := by
  by_contra ne
  obtain ⟨n,hn,i,hi⟩ := ctrl (p - q) (Ideal.Quotient.eq.mp eq) (sub_ne_zero.mpr ne)
  have zp : p.coeff n = 0 := by
    by_contra h
    exact hp n h i hi
  have zq : q.coeff n = 0 := by
    by_contra h
    exact hq n h i hi
  exact hn (by simp [zp,zq])

theorem coordinateInjectiveNative38 {σ ι K : Type*} [Field K]
    (m : ι → σ →₀ ℕ) (I : Ideal (MvPolynomial σ K))
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (S : Finset σ) (avoid : ∀ i, ¬ (m i).support ⊆ S)
    (A : Subalgebra K (MvPolynomial σ K))
    (supp : ∀ p : A, ∀ n, p.val.coeff n ≠ 0 → n.support ⊆ S) :
    Function.Injective (fun p : A => Ideal.Quotient.mk I p.val) := by
  intro p q eq
  apply Subtype.ext
  exact standardRepresentativesNative38 m I ctrl p.val q.val
    (fun n hn => (standardOnNative33 m S).mpr avoid n (supp p n hn))
    (fun n hn => (standardOnNative33 m S).mpr avoid n (supp q n hn)) eq

#print axioms coordinateInjectiveNative38
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
