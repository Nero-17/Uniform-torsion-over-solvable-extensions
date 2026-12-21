import CopyReturn24
namespace Q473Plus.Lie.Nearby
open Matrix
theorem copy_along24 {R I B L : Type} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype L] (p : R) (δ b k : ℕ) (A C : Matrix I I R)
    (ca : C * A = p^δ • (1 : Matrix I I R))
    (F : L → Matrix I I R) (x : L → I → R) (w : I → R)
    (i : I) (hi : IsUnit (w i)) (hx : (∑ l, F l *ᵥ x l) = p^b • w)
    (l : L) (j u : I) (least : ∀ t s, F l i j ∣ F t i s)
    (hmin : ∀ r, (A *ᵥ w) u ∣ (A *ᵥ w) r)
    (along : ∀ s, ∃ c : R, ∀ r, p^k ∣ F l r s - c * w r)
    (m D : B → ℕ) (e : (Σ t, Fin (m t) × Fin (D t)) ≃ I)
    (hm : ∀ t, 2 ≤ m t) (Z : Matrix I I R) (hZ : Z = A * F l * C)
    (off : ∀ (s t : B), s ≠ t → ∀ a h v z, Z (e ⟨s,a,v⟩) (e ⟨t,h,z⟩) = 0)
    (cross : ∀ t (a h : Fin (m t)), a ≠ h → ∀ v z, Z (e ⟨t,a,v⟩) (e ⟨t,h,z⟩) = 0)
    (same : ∀ t (a h : Fin (m t)) v z, Z (e ⟨t,a,v⟩) (e ⟨t,a,z⟩) =
      Z (e ⟨t,h,v⟩) (e ⟨t,h,z⟩)) : p^k ∣ p^(2*δ+b) := by
  classical
  choose c hc using along
  have left (s r : I) : p^k ∣ (A * F l) r s - c s * (A *ᵥ w) r := by
    change p^k ∣ (A * F l) r s - c s * (∑ a, A r a * w a)
    rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro a _
    rw [show A r a * F l a s - c s * (A r a * w a) = A r a * (F l a s - c s * w a) by ring]
    exact dvd_mul_of_dvd_right (hc s a) _
  have moved : ∀ t, ∃ d : R, ∀ r, p^k ∣ Z r t - d * (A *ᵥ w) r := by
    intro t
    refine ⟨∑ s, c s * C s t, ?_⟩
    intro r
    rw [hZ, Matrix.mul_apply (A * F l), Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro s _
    rw [show (A * F l) r s * C s t - c s * C s t * (A *ᵥ w) r = ((A * F l) r s - c s * (A *ᵥ w) r) * C s t by ring]
    exact dvd_mul_of_dvd_left (left s r) _
  have copied := copied_columns13 (p^k) m D e hm Z (A *ᵥ w) u hmin moved off cross same
  have back : p^k ∣ (C * Z * A) i j := by
    rw [Matrix.mul_apply (C * Z)]
    apply Finset.dvd_sum
    intro s _
    apply dvd_mul_of_dvd_left
    rw [Matrix.mul_apply C]
    exact Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (copied r s) _
  rw [hZ, ← Matrix.mul_assoc C (A * F l) C, ← Matrix.mul_assoc C A (F l),
    Matrix.mul_assoc _ C A, ca, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_add, ← two_mul] at back
  rw [pow_add p (2*δ) b]
  exact back.trans (mul_dvd_mul_left _ (compressed_least24 p b F x w i hi hx l j least))
end Q473Plus.Lie.Nearby
