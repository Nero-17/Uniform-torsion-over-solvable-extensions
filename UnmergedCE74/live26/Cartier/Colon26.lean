import Colon25
import ColonLift12
namespace Cartier473
open MvPolynomial

theorem colon_chart26 {k ι B A S : Type*} [CommRing k] [CommRing B]
    [CommRing A] [CommRing S] (φ : MvPolynomial ι k →+* B) (i : ι)
    (pivot : φ (X i) = 1) (J : Ideal (MvPolynomial ι k))
    [Algebra (MvPolynomial ι k ⧸ J) A]
    [IsLocalization.Away (Ideal.Quotient.mk J (X i)) A]
    (q : B →+* S) (r : S →+* A)
    (compat : ∀ a : MvPolynomial ι k, ∀ n : ℕ, a.IsHomogeneous n →
      r (q (φ a)) * (algebraMap (MvPolynomial ι k ⧸ J) A (Ideal.Quotient.mk J (X i))) ^ n =
        algebraMap (MvPolynomial ι k ⧸ J) A (Ideal.Quotient.mk J a))
    (L : MvPolynomial ι k) (d : ℕ) (hd : L.IsHomogeneous d)
    (image : ∀ a ∈ J, φ a ∈ RingHom.ker q)
    (lift : ∀ z : B, ∃ a : MvPolynomial ι k, ∃ n : ℕ, a.IsHomogeneous n ∧ φ a = z)
    (cutoff : ℕ) (cancel : ∀ n ≥ cutoff, ∀ a : MvPolynomial ι k,
      a.IsHomogeneous n → L * a ∈ J → a ∈ J) :
    {z : B | φ L * z ∈ RingHom.ker q} = (RingHom.ker q : Set B) :=
  colonLift12 φ i pivot J (RingHom.ker q) L d hd image lift
    (clear_chart25 φ i J q r compat) cutoff cancel

end Cartier473
