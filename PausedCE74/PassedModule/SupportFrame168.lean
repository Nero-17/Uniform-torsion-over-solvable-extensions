import FrameChange164
namespace Cartier473
variable {R : Type*} [CommRing R] {J : Ideal R}
theorem frameTop168 (e : R ≃ₗ[R] J) :
    IsUnit (e 1 : R) ↔ J = ⊤ := by
  constructor
  · rintro ⟨u, hu⟩
    apply top_unique
    intro x _
    have hm := J.mul_mem_left (x * (↑(u⁻¹) : R)) (e 1).property
    rw [← hu, mul_assoc, show (↑(u⁻¹) : R) * ↑u = 1 from u.inv_val, mul_one] at hm
    exact hm
  · intro hj
    have h1 : (1 : R) ∈ J := by rw [hj]; exact Submodule.mem_top
    obtain ⟨x,hx⟩ := e.surjective ⟨1,h1⟩
    have hm : x * (e 1 : R) = 1 := by
      rw [← frameApply164 e x, hx]
    exact ⟨⟨(e 1 : R),x,(mul_comm _ _).trans hm,hm⟩,rfl⟩

theorem powerMax168 [IsLocalRing R] {x y : R} {n : ℕ} (hn : 0 < n)
    (u : Rˣ) (h : x ^ n = (u : R) * y) :
    x ∈ IsLocalRing.maximalIdeal R ↔ y ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro hx
    have hp : x ^ n ∈ IsLocalRing.maximalIdeal R := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ hx
    rw [h] at hp
    have hm := (IsLocalRing.maximalIdeal R).mul_mem_left (↑(u⁻¹) : R) hp
    rw [← mul_assoc, show (↑(u⁻¹) : R) * ↑u = 1 from u.inv_val, one_mul] at hm
    exact hm
  · intro hy
    have hp : x ^ n ∈ IsLocalRing.maximalIdeal R := by
      rw [h]
      exact Ideal.mul_mem_left _ _ hy
    have hprime : (IsLocalRing.maximalIdeal R).IsPrime := inferInstance
    exact hprime.mem_of_pow_mem n hp

theorem frameNonunit168 [IsLocalRing R] (e : R ≃ₗ[R] J) {y : R} {n : ℕ}
    (hn : 0 < n) (u : Rˣ) (h : (e 1 : R) ^ n = (u : R) * y) :
    J ≠ ⊤ ↔ ¬ IsUnit y :=
  (not_congr (frameTop168 e)).symm.trans (powerMax168 hn u h)
end Cartier473
