import Colon24
namespace Cartier473
open MvPolynomial

theorem clear_chart25 {k ι B A S : Type*} [CommRing k] [CommRing B]
    [CommRing A] [CommRing S] (φ : MvPolynomial ι k →+* B) (i : ι)
    (J : Ideal (MvPolynomial ι k)) [Algebra (MvPolynomial ι k ⧸ J) A]
    [IsLocalization.Away (Ideal.Quotient.mk J (X i)) A]
    (q : B →+* S) (r : S →+* A)
    (compat : ∀ a : MvPolynomial ι k, ∀ n : ℕ, a.IsHomogeneous n →
      r (q (φ a)) * (algebraMap (MvPolynomial ι k ⧸ J) A (Ideal.Quotient.mk J (X i))) ^ n =
        algebraMap (MvPolynomial ι k ⧸ J) A (Ideal.Quotient.mk J a))
    (a : MvPolynomial ι k) (n : ℕ) (ha : a.IsHomogeneous n)
    (hz : φ a ∈ RingHom.ker q) : ∃ m : ℕ, X i ^ m * a ∈ J := by
  change q (φ a) = 0 at hz
  apply clear_kernel24 (A := A) J (X i) a
  rw [← compat a n ha, hz, map_zero, zero_mul]

end Cartier473
