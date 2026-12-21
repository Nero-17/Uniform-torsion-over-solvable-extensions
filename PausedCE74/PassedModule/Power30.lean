import Power27

open MvPolynomial
namespace Cartier473

variable {σ k B T : Type*} [CommRing k] [DecidableEq σ] [CommRing B] [CommRing T]

theorem power30_lift (i : σ) (q : MvPolynomial {j : σ // j ≠ i} k →+* B)
    (r : B →+* T) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (z : T) : ∃ a : MvPolynomial σ k, ∃ n : ℕ,
      a.IsHomogeneous n ∧ r (q (dehom11 k i a)) = z :=
  dehom24_chart i (r.comp q) (hr.comp hq) z

theorem power30_image (i : σ) (q : MvPolynomial {j : σ // j ≠ i} k →+* B)
    (r : B →+* T) (J : Ideal (MvPolynomial σ k)) (H : Ideal B)
    (eqJ : Ideal.map q (Ideal.map (dehom11 k i) J) = H) :
    Ideal.map (r.comp q) (Ideal.map (dehom11 k i) J) = Ideal.map r H := by
  have e := congrArg (Ideal.map r) eqJ
  rw [Ideal.map_map] at e
  exact e

theorem power30_colon (i : σ) (q : MvPolynomial {j : σ // j ≠ i} k →+* B)
    (r : B →+* T) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (J : Ideal (MvPolynomial σ k)) (H : Ideal B) (L : MvPolynomial σ k)
    (d : ℕ) (hd : L.IsHomogeneous d)
    (eqJ : Ideal.map q (Ideal.map (dehom11 k i) J) = H)
    (clear : ∀ a : MvPolynomial σ k, ∀ n : ℕ, a.IsHomogeneous n →
      r (q (dehom11 k i a)) ∈ Ideal.map r H → ∃ m : ℕ, X i ^ m * a ∈ J)
    (cutoff : ℕ)
    (cancel : ∀ n ≥ cutoff, ∀ a : MvPolynomial σ k, a.IsHomogeneous n →
      L * a ∈ J → a ∈ J) :
    {z : T | r (q (dehom11 k i L)) * z ∈ Ideal.map r H} =
      (Ideal.map r H : Set T) :=
  power27_colon i (r.comp q) (hr.comp hq) J (Ideal.map r H) L d hd
    (power30_image i q r J H eqJ) clear cutoff cancel

end Cartier473
