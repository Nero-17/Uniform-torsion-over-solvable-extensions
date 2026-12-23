import Mathlib

namespace Q473.Approx2223

/-- The first block consists of Lie and representation identities.
The second block evaluates the balanced brackets on the vector.
All coordinates, including the vector, are lifted simultaneously. -/
theorem lift_primitive {R σ I J D : Type*} [CommRing R]
    [Fintype I] [Fintype J] [Fintype σ]
    (F : I ⊕ J → MvPolynomial σ R) (vec : D → σ)
    (p : R) (A n c : ℕ) (hn : 2 ≤ n)
    (approx : ∀ (t : ℕ), 0 < t → ∀ x : σ → R,
      (∀ i, p ^ (A * t) ∣ MvPolynomial.eval x (F i)) →
      ∃ y : σ → R, (∀ i, MvPolynomial.eval y (F i) = 0) ∧
        ∀ s, p ^ t ∣ x s - y s)
    (x : σ → R) (prim : ∃ d, ¬ p ∣ x (vec d))
    (laws : ∀ i, MvPolynomial.eval x (F (.inl i)) = 0)
    (brackets : ∀ j, p ^ (A * (n+c)) ∣ MvPolynomial.eval x (F (.inr j))) :
    ∃ y : σ → R, (∀ i, MvPolynomial.eval y (F i) = 0) ∧
      (∀ s, p ^ (n+c) ∣ x s - y s) ∧
      (∃ d, ¬ p ∣ y (vec d)) ∧ (fun d => y (vec d)) ≠ 0 := by
  have pos : 0 < n+c := by omega
  have modular : ∀ i, p ^ (A * (n+c)) ∣ MvPolynomial.eval x (F i) := by
    rintro (i | j)
    · rw [laws i]
      exact dvd_zero _
    · exact brackets j
  obtain ⟨y, exactY, congrY⟩ := approx (n+c) pos x modular
  obtain ⟨d, hd⟩ := prim
  have hy : ¬ p ∣ y (vec d) := by
    intro h
    apply hd
    have hsub : p ∣ x (vec d) - y (vec d) :=
      dvd_trans (dvd_pow_self p (by omega : n+c ≠ 0)) (congrY (vec d))
    simpa only [sub_add_cancel] using dvd_add hsub h
  refine ⟨y, exactY, congrY, ⟨d, hy⟩, ?_⟩
  intro hz
  have hzero : y (vec d) = 0 := congrFun hz d
  apply hy
  rw [hzero]
  exact dvd_zero _

end Q473.Approx2223
