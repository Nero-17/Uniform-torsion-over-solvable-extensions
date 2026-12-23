import Mathlib

namespace Q473.CE74.Nearby2323
variable {O L I J : Type*} [CommRing O] [IsDomain O] [Field L]
    [Algebra O L] [IsFractionRing O L] [Fintype J]

theorem normalized (ell : O) (n b : ℕ) (hb : b < n)
    (x : I → I → O) (w : I → O) (r : I) (hr : IsUnit (w r))
    (cols : ∀ j, ∃ t, ∀ i, ell ^ n ∣ x i j - w i * t)
    (p q : I) (hc : x p q ≠ 0) (small : x p q ∣ ell ^ b)
    (least : ∀ i j, x p q ∣ x i j) :
    ∃ (y : I → I → O) (u : I → O), y p q = 1 ∧
      (∀ i j, x i j = x p q * y i j) ∧
      ∀ i j, ell ^ (n-b) ∣ y i j - w i * u j := by
  classical
  choose y hy using least
  obtain ⟨v,hv⟩ := hr.exists_right_inv
  refine ⟨y, fun j => v * y r j, mul_left_cancel₀ hc ?_, hy, ?_⟩
  · rw [mul_one]
    exact (hy p q).symm
  intro i j
  obtain ⟨t,ht⟩ := cols j
  obtain ⟨a,ha⟩ := ht i
  obtain ⟨z,hz⟩ := ht r
  obtain ⟨k,hk⟩ := small
  have hn : ell ^ n = x p q * k * ell ^ (n-b) := by
    rw [← hk, ← pow_add, Nat.add_sub_of_le hb.le]
  refine ⟨k * (a - w i * v * z), mul_left_cancel₀ hc ?_⟩
  calc
    _ = x i j - w i * v * x r j := by rw [hy i j, hy r j]; ring
    _ = (x i j - w i * t) - w i * v * (x r j - w r * t) := by
      linear_combination -(w i * t) * hv
    _ = _ := by rw [ha,hz,hn]; ring

theorem contradiction (ell : O) (n b : ℕ) (hb : b < n)
    (E : Submodule L (I → I → L))
    (beta : J → L) (f : J → I → I → L) (hf : ∀ k, f k ∈ E)
    (x : I → I → O) (hx : (fun i j => algebraMap O L (x i j)) =
      ∑ k, beta k • f k)
    (w : I → O) (r : I) (hr : IsUnit (w r))
    (cols : ∀ j, ∃ t, ∀ i, ell ^ n ∣ x i j - w i * t)
    (p q : I) (hc : x p q ≠ 0) (small : x p q ∣ ell ^ b)
    (least : ∀ i j, x p q ∣ x i j)
    (approx_rank : ∀ y : I → I → O, (fun i j => algebraMap O L (y i j)) ∈ E →
      (∃ i j, IsUnit (y i j)) → ∀ a u : I → O,
      (∀ i j, ell ^ (n-b) ∣ y i j - a i * u j) → False) : False := by
  obtain ⟨y,u,hone,hy,hcong⟩ := normalized ell n b hb x w r hr cols p q hc small least
  have hE : (fun i j => algebraMap O L (x i j)) ∈ E := by
    rw [hx]
    exact E.sum_mem fun k _ => E.smul_mem _ (hf k)
  have hn : algebraMap O L (x p q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hc
  refine approx_rank y ?_ ⟨p,q,by rw [hone]; exact isUnit_one⟩ w u hcong
  have eq : (fun i j => algebraMap O L (y i j)) =
      (algebraMap O L (x p q))⁻¹ • (fun i j => algebraMap O L (x i j)) := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hy i j, map_mul, inv_mul_cancel_left₀ hn]
  rw [eq]
  exact E.smul_mem _ hE

end Q473.CE74.Nearby2323
