import Mathlib

namespace Q473Plus.Lie.Grid.Model
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem comm_error69 (p : R) (a : ℕ) (u v : Aˣ) (X Y : A)
    (hu : (u : A) - 1 = p^a • X) (hv : (v : A) - 1 = p^a • Y) :
    ∃ z : A, ((↑(u*v*u⁻¹*v⁻¹) : A) - 1) - p^(2*a) • (X*Y-Y*X) = p^(3*a-1) • z := by
  have inv (t : Aˣ) (Z : A) (h : (t : A) - 1 = p^a • Z) :
      (↑(t⁻¹) : A) - 1 = p^a • (-(Z * ↑(t⁻¹))) := by
    rw [smul_neg, ← smul_mul_assoc, ← h, sub_mul, Units.mul_inv, one_mul, neg_sub]
  have hi : (↑(u⁻¹) : A) * ↑(v⁻¹) - 1 =
      p^a • (-(X * ↑(u⁻¹)) * ↑(v⁻¹) + -(Y * ↑(v⁻¹))) := by
    rw [smul_add, ← smul_mul_assoc, ← inv u X hu, ← inv v Y hv, sub_mul, one_mul]
    abel
  have hb : (u : A)*↑v - ↑v*↑u = p^(2*a) • (X*Y-Y*X) := by
    calc
      _ = ((u : A)-1)*(↑v-1) - (↑v-1)*(↑u-1) := by noncomm_ring
      _ = _ := by
        rw [hu, hv, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          ← smul_sub, ← smul_sub, smul_smul, ← pow_add, two_mul]
  have hc : (↑(u*v*u⁻¹*v⁻¹) : A) - 1 = ((u : A)*↑v - ↑v*↑u) * (↑(u⁻¹)*↑(v⁻¹)) := by
    simp only [Units.val_mul, sub_mul, ← mul_assoc]
    rw [mul_assoc (↑v : A) ↑u ↑(u⁻¹), Units.mul_inv, mul_one, Units.mul_inv]
  rw [hc, hb]
  have sub (b t : A) : b*t-b = b*(t-1) := by rw [mul_sub, mul_one]
  rw [sub, hi, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  refine ⟨p^(2*a+a-(3*a-1)) • ((X*Y-Y*X) * (-(X * ↑(u⁻¹)) * ↑(v⁻¹) + -(Y * ↑(v⁻¹)))), ?_⟩
  rw [smul_smul, ← pow_add, show 3*a-1+(2*a+a-(3*a-1)) = 2*a+a by omega]

end Q473Plus.Lie.Grid.Model
