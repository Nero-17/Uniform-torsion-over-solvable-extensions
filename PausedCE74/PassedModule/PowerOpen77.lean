import PowerNat76
open MvPolynomial
namespace Cartier473
variable {σ k B C : Type*} [CommRing k] [DecidableEq σ] [CommRing B] [CommRing C]
theorem powerOpen77 (i j : σ)
    (r : MvPolynomial {l : σ // l ≠ j} k →+* B)
    (s : MvPolynomial {l : σ // l ≠ j} k →+* C)
    (p : B →+* C) (comm : p.comp r = s)
    (unit : IsUnit (r (dehom11 k j (X i))))
    (J : Ideal (MvPolynomial σ k)) (a : MvPolynomial σ k)
    (clear : ∃ m : ℕ, X i ^ m * a ∈ J) :
    IsUnit (s (dehom11 k j (X i))) ∧
    s (dehom11 k j a) ∈ Ideal.map s (Ideal.map (dehom11 k j) J) := by
  have mapped : IsUnit (s (dehom11 k j (X i))) := by
    rw [← comm]
    exact unit.map p
  exact ⟨mapped, powerNat76_overlap i j s mapped J a clear⟩
end Cartier473
