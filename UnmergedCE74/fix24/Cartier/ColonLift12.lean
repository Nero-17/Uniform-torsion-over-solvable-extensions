import Power11

namespace Cartier473

open MvPolynomial

theorem colonLift12 {k ι B : Type*} [CommRing k] [CommRing B]
    (φ : MvPolynomial ι k →+* B) (i : ι) (pivot : φ (X i) = 1)
    (J : Ideal (MvPolynomial ι k)) (H : Ideal B)
    (L : MvPolynomial ι k) (d : ℕ) (hd : L.IsHomogeneous d)
    (image : ∀ a ∈ J, φ a ∈ H)
    (lift : ∀ z : B, ∃ a : MvPolynomial ι k, ∃ n : ℕ, a.IsHomogeneous n ∧ φ a = z)
    (clear : ∀ a : MvPolynomial ι k, ∀ n : ℕ, a.IsHomogeneous n →
      φ a ∈ H → ∃ m : ℕ, X i ^ m * a ∈ J)
    (cutoff : ℕ)
    (cancel : ∀ n ≥ cutoff, ∀ a : MvPolynomial ι k, a.IsHomogeneous n →
      L * a ∈ J → a ∈ J) :
    {z : B | φ L * z ∈ H} = (H : Set B) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, n, ha, rfl⟩ := lift z
    have hm : φ (L * a) ∈ H := by rw [map_mul]; exact hz
    obtain ⟨m, hm⟩ := clear _ _ (hd.mul ha) hm
    have hm' : L * (X i ^ m * a) ∈ J := by
      rw [mul_left_comm]
      exact hm
    have hx : (X i : MvPolynomial ι k).IsHomogeneous 1 := by apply isHomogeneous_X
    have hp : (X i ^ cutoff * (X i ^ m * a)).IsHomogeneous (cutoff + (m + n)) := by
      simpa only [Nat.mul_one, Nat.one_mul] using
        (hx.pow cutoff).mul ((hx.pow m).mul ha)
    have hr := cancel _ (Nat.le_add_right cutoff (m + n)) _ hp (by
      rw [mul_left_comm]
      exact J.mul_mem_left _ hm')
    change φ a ∈ H
    simpa only [map_mul, map_pow, pivot, one_pow, one_mul] using image _ hr
  · intro hz
    exact H.mul_mem_left _ hz

end Cartier473

