import Power27
import Colon24
open MvPolynomial
namespace Cartier473
theorem colon28 {k σ B A : Type*} [CommRing k] [CommRing B] [CommRing A] [DecidableEq σ]
    (i : σ) (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (J : Ideal (MvPolynomial σ k)) (H : Ideal B)
    (L : MvPolynomial σ k) (d : ℕ) (hd : L.IsHomogeneous d)
    (eqJ : Ideal.map q (Ideal.map (dehom11 k i) J) = H)
    [Algebra (MvPolynomial σ k ⧸ J) A]
    [IsLocalization.Away (Ideal.Quotient.mk J (X i)) A]
    (r : (B ⧸ H) →+* A)
    (compat : ∀ a : MvPolynomial σ k, ∀ n : ℕ, a.IsHomogeneous n →
      r (Ideal.Quotient.mk H (q (dehom11 k i a))) *
        (algebraMap (MvPolynomial σ k ⧸ J) A (Ideal.Quotient.mk J (X i))) ^ n =
        algebraMap (MvPolynomial σ k ⧸ J) A (Ideal.Quotient.mk J a))
    (cutoff : ℕ)
    (cancel : ∀ n ≥ cutoff, ∀ a : MvPolynomial σ k, a.IsHomogeneous n →
      L * a ∈ J → a ∈ J) :
    {z : B | q (dehom11 k i L) * z ∈ H} = (H : Set B) := by
  refine power27_colon i q hq J H L d hd eqJ ?_ cutoff cancel
  intro a n ha hz
  apply clear_kernel24 (A := A) J (X i) a
  rw [← compat a n ha, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, zero_mul]

end Cartier473
