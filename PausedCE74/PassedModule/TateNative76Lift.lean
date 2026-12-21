import TateNative67Trace
namespace Q473Plus.TateQuotient48
variable {G R I : Type} [Group G] [Fintype G] [CommRing R] [Fintype I]
    (ρ : G →* (R ≃+* R)) (a b : I → R)
    (one : ∑ i, a i * ρ 1 (b i) = 1)
    (zero : ∀ g : G, g ≠ 1 → ∑ i, a i * ρ g (b i) = 0)

include one zero in
theorem expand76 (x : R) : (∑ i, a i * ∑ g : G, ρ g (b i * x)) = x := by
  classical
  simp only [Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g : G, (∑ i, a i * ρ g (b i)) * ρ g x := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = (∑ i, a i * ρ 1 (b i)) * ρ 1 x := by
      apply Finset.sum_eq_single 1
      · intro g _ hg
        rw [zero g hg, zero_mul]
      · simp
    _ = x := by rw [one, one_mul, map_one]; rfl


include one zero in
theorem reverse76 (x : R) : (∑ i, b i * ∑ g : G, ρ g (a i * x)) = x := by
  apply expand76 ρ b a
  · rw [map_one] at one ⊢
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (b i) (a i))).trans one
  · intro g hg
    have h := congrArg (fun y : R => ρ g y) (zero g⁻¹ (inv_ne_one.mpr hg))
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    rw [map_mul]
    have hi : ρ g (ρ g⁻¹ (b i)) = b i := by
      change (ρ g * ρ g⁻¹) (b i) = b i
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hi, mul_comm]

variable {S : Type} [CommRing S] (f h : R →+* S)
    (agree : ∀ r : R, (∀ g, ρ g r = r) → f r = h r)

include one zero agree in
theorem balanced76 (x : R) :
    (∑ i, f (x * a i) * h (b i)) = ∑ j, f (a j) * h (x * b j) := by
  calc
    _ = ∑ i, ∑ j, f (a j) * h (b i * ∑ g : G, ρ g (b j * (x * a i))) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← expand76 ρ a b one zero (x * a i), map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_mul, agree _ (traceFixed67 ρ _)]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← map_sum]
      have he (i : I) : b j * (x * a i) = a i * (x * b j) := by ring
      simp only [he, reverse76 ρ a b one zero]

include one zero agree in
theorem squareZeroUnique76
    (sq : ∀ x y : R, (f x - h x) * (f y - h y) = 0) :
    f = h := by
  have norm : ∑ i, a i * b i = 1 := by rw [map_one] at one; exact one
  apply RingHom.ext
  intro x
  have he := balanced76 ρ a b one zero f h agree x
  have kill : (f x - h x) * (∑ i, f (a i) * h (b i)) = 0 := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_zero]
    simp only [map_mul, mul_assoc] at he
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he
  have diff : (f x - h x) * (∑ i, f (a i) * f (b i)) =
      (f x - h x) * (∑ i, f (a i) * h (b i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm (f x - h x) (f (a i)), mul_left_comm (f x - h x) (f (a i))]
    exact congrArg (fun z => f (a i) * z) (sub_eq_zero.mp (by rw [← mul_sub, sq]))
  rw [← diff, ← show f (∑ i, a i * b i) = ∑ i, f (a i) * f (b i) by simp only [map_sum, map_mul],
    norm, map_one, mul_one] at kill
  exact sub_eq_zero.mp kill

end Q473Plus.TateQuotient48
