import CopyColumns13

namespace Q473Plus.Lie.Nearby
open Matrix

theorem compressed_least24 {R I J L : Type} [CommRing R] [Fintype J] [Fintype L]
    (p : R) (b : ℕ) (F : L → Matrix I J R) (x : L → J → R) (w : I → R)
    (i : I) (hi : IsUnit (w i)) (hx : (∑ l, F l *ᵥ x l) = p ^ b • w)
    (l : L) (j : J) (least : ∀ t s, F l i j ∣ F t i s) : F l i j ∣ p ^ b := by
  have hd : F l i j ∣ (∑ t, F t *ᵥ x t) i := by
    rw [Finset.sum_apply]
    apply Finset.dvd_sum
    intro t _
    change F l i j ∣ ∑ s, F t i s * x t s
    exact Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left (least t s) _
  rw [hx, Pi.smul_apply, smul_eq_mul] at hd
  obtain ⟨a, ha⟩ := hi
  rw [← ha] at hd
  simpa only [mul_assoc, Units.mul_inv, mul_one] using
    dvd_mul_of_dvd_left hd (↑(a⁻¹) : R)

theorem copyReturn24 {R I B : Type} [CommRing R] [Fintype I] [DecidableEq I]
    (p : R) (δ b k : ℕ) (A C X : Matrix I I R)
    (ca : C * A = p^δ • (1 : Matrix I I R))
    (i j u : I) (hx : X i j ∣ p^b)
    (hmin : ∀ r, (A * X) u j ∣ (A * X) r j)
    (m D : B → ℕ) (e : (Σ l, Fin (m l) × Fin (D l)) ≃ I)
    (hm : ∀ l, 2 ≤ m l) (Z : Matrix I I R) (hZ : Z = X i j • (A * X * C))
    (along : ∀ t, ∃ c : R, ∀ r, p^(k+b) ∣ Z r t - c * (A * X) r j)
    (off : ∀ (l t : B), l ≠ t → ∀ a h v z, Z (e ⟨l,a,v⟩) (e ⟨t,h,z⟩) = 0)
    (cross : ∀ l (a h : Fin (m l)), a ≠ h → ∀ v z, Z (e ⟨l,a,v⟩) (e ⟨l,h,z⟩) = 0)
    (same : ∀ l (a h : Fin (m l)) v z, Z (e ⟨l,a,v⟩) (e ⟨l,a,z⟩) =
      Z (e ⟨l,h,v⟩) (e ⟨l,h,z⟩)) :
    p^(k+b) ∣ p^(2*δ + 2*b) := by
  have copied := copied_columns13 (p^(k+b)) m D e hm Z (fun r => (A * X) r j)
    u hmin along off cross same
  rw [hZ] at copied
  have hback : (A * X) u j ∣ p^δ * X i j := by
    have h : (A * X) u j ∣ (C * (A * X)) i j := by
      rw [Matrix.mul_apply C]
      exact Finset.dvd_sum (fun r _ => dvd_mul_of_dvd_right (hmin r) _)
    rw [← Matrix.mul_assoc C A X, ca, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul] at h
    exact h
  have hcol : p^(k+b) ∣ X i j * ((A * X * C) * A) u j := by
    rw [Matrix.mul_apply (A * X * C), Finset.mul_sum]
    apply Finset.dvd_sum
    intro t _
    rw [← mul_assoc (X i j) ((A * X * C) u t) (A t j)]
    exact dvd_mul_of_dvd_left (copied u t) _
  rw [Matrix.mul_assoc (A * X) C A, ca, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul] at hcol
  calc
    p^(k+b) ∣ X i j * (p^δ * (p^δ * X i j)) :=
      hcol.trans (mul_dvd_mul_left _ (mul_dvd_mul_left _ hback))
    _ = p^(2*δ) * (X i j)^2 := by rw [two_mul, pow_add]; ring
    _ ∣ p^(2*δ) * (p^b)^2 := mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hx 2)
    _ = p^(2*δ + 2*b) := by rw [← pow_mul, ← pow_add, Nat.mul_comm b 2]

end Q473Plus.Lie.Nearby
