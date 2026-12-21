import CadTateThreeRigid

namespace Q473Plus.Cad
open Matrix

private theorem finiteImageW02 {G M : Type*} [Group G] [_root_.Finite G] [Monoid M]
    (ρ : G →* M) (x : G) : IsOfFinOrder (ρ x) := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow, h, map_one]

theorem integral_matrix_rigid1411 {n : ℕ} (a : AddAut (Fin n → ℤ))
    (finite : IsOfFinOrder a) (V : Matrix (Fin n) (Fin n) ℤ)
    (matrix : ∀ x, a x = (1 + (3 : ℕ) • V) *ᵥ x) : a = 1 := by
  apply tateThreeRigid2970 _ _ a finite
  · intro x
    refine ⟨V *ᵥ x, ?_⟩
    rw [matrix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      add_sub_cancel_left]
  · intro x hx
    funext i
    have h := congrFun hx i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
    change x i = 0
    omega
  · intro x hx
    funext i
    change x i = 0
    by_contra hn
    obtain ⟨y, hy⟩ := hx (x i).natAbs
    have he := congrFun hy i
    rw [Pi.smul_apply, nsmul_eq_mul] at he
    have hd : 3 ^ (x i).natAbs ∣ (x i).natAbs := by
      have ha := congrArg Int.natAbs he
      rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
      exact ⟨(y i).natAbs, ha⟩
    have hlt : (x i).natAbs < 3 ^ (x i).natAbs :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)

theorem faithful_matrix_descent1411 {H : Type*} [Group H] [Finite H] {n : ℕ}
    (ρ : H →* AddAut (Fin n → ℤ)) (faithful : Function.Injective ρ)
    (f conjugate : H) (V : Matrix (Fin n) (Fin n) ℤ)
    (matrix : ∀ x, ρ (f⁻¹ * conjugate) x = (1 + (3 : ℕ) • V) *ᵥ x) :
    conjugate = f := by
  have h : f⁻¹ * conjugate = 1 := by
    apply faithful
    rw [map_one]
    exact integral_matrix_rigid1411 (ρ (f⁻¹ * conjugate)) (finiteImageW02 ρ (f⁻¹ * conjugate)) V matrix
  exact (inv_mul_eq_one.mp h).symm

end Q473Plus.Cad
