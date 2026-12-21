import Power24
import ColonLift12
open MvPolynomial
namespace Cartier473

theorem power26_colon {k σ B : Type*} [CommRing k] [CommRing B] [DecidableEq σ]
    (i : σ) (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (J : Ideal (MvPolynomial σ k)) (H : Ideal B)
    (L : MvPolynomial σ k) (d : ℕ) (hd : L.IsHomogeneous d)
    (image : ∀ a ∈ J, q (dehom11 k i a) ∈ H)
    (clear : ∀ a : MvPolynomial σ k, ∀ n : ℕ, a.IsHomogeneous n →
      q (dehom11 k i a) ∈ H → ∃ m : ℕ, X i ^ m * a ∈ J)
    (cutoff : ℕ)
    (cancel : ∀ n ≥ cutoff, ∀ a : MvPolynomial σ k, a.IsHomogeneous n →
      L * a ∈ J → a ∈ J) :
    {z : B | q (dehom11 k i L) * z ∈ H} = (H : Set B) := by
  have pivot : (q.comp (dehom11 k i)) (X i) = 1 := by
    rw [RingHom.comp_apply, dehom11_pivot, map_one]
  exact colonLift12 (q.comp (dehom11 k i)) i pivot J H L d hd image
    (dehom24_chart i q hq) clear cutoff cancel

end Cartier473
