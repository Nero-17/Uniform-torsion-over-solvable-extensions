import Power26
import ColonLift12
open MvPolynomial
namespace Cartier473

theorem power27_colon {k σ B : Type*} [CommRing k] [CommRing B] [DecidableEq σ]
    (i : σ) (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (J : Ideal (MvPolynomial σ k)) (H : Ideal B)
    (L : MvPolynomial σ k) (d : ℕ) (hd : L.IsHomogeneous d)
    (eqJ : Ideal.map q (Ideal.map (dehom11 k i) J) = H)
    (clear : ∀ a : MvPolynomial σ k, ∀ n : ℕ, a.IsHomogeneous n →
      q (dehom11 k i a) ∈ H → ∃ m : ℕ, X i ^ m * a ∈ J)
    (cutoff : ℕ)
    (cancel : ∀ n ≥ cutoff, ∀ a : MvPolynomial σ k, a.IsHomogeneous n →
      L * a ∈ J → a ∈ J) :
    {z : B | q (dehom11 k i L) * z ∈ H} = (H : Set B) := by
  refine power26_colon i q hq J H L d hd ?_ clear cutoff cancel
  intro a ha
  rw [← eqJ]
  exact Ideal.mem_map_of_mem q (Ideal.mem_map_of_mem (dehom11 k i) ha)

end Cartier473
