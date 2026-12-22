import Q473Plus.Effect.BoundedCatalog
import Q473Plus.Effect.RegularMetric

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {k n : ℕ} {R : Type} [Ring R]

theorem table_norm (c : ProductTable k) (j : Fin k) (w : Fin k → ℂ) :
    ‖fun t => ∑ l, (c j l t : ℂ) * w l‖ ≤ (tableBound c : ℝ) * ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro t
  calc
    _ ≤ ∑ l, ‖(c j l t : ℂ) * w l‖ := norm_sum_le _ _
    _ ≤ ∑ l, ((c j l t).natAbs : ℝ) * ‖w‖ := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul,Complex.norm_intCast,show ((c j l t).natAbs : ℝ) = |(c j l t : ℝ)| by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w l) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      unfold tableBound
      apply le_trans _ (Nat.le_add_right _ _)
      apply le_trans _ (Finset.single_le_sum (f := fun i => ∑ u, ∑ v, (c i u v).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      exact Finset.sum_le_sum fun l _ => Finset.single_le_sum
        (f := fun v => (c j l v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

theorem table_eigen (D : Coordinates (1 : R) k)
    (f : R →+* Matrix (Fin n) (Fin n) ℂ) (i j : Fin k)
    (z : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (he : (f (basisElement D i * basisElement D j)).mulVec v = z • v) :
    ‖z‖ ≤ ((tableBound (regularCoefficients D) ^ 2 : ℕ) : ℝ) := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hv
  let W : R →+ ℂ := {
    toFun a := (f a).mulVec v l
    map_zero' := by simp
    map_add' := by intros; simp [Matrix.add_mulVec] }
  let y := fun t => W (basisElement D t)
  have hn : y ≠ 0 := by
    intro hz
    have h0 : W 1 = 0 := by
      obtain ⟨u,hu⟩ := basis_expansion D 1
      rw [hu,map_sum]
      apply Finset.sum_eq_zero
      intro a _
      rw [map_zsmul,show W (basisElement D a) = 0 from congrFun hz a,smul_zero]
    change (f 1).mulVec v l = 0 at h0
    rw [map_one,Matrix.one_mulVec] at h0
    exact hl h0
  let c := regularCoefficients D
  let T := fun (a : Fin k) (w : Fin k → ℂ) (t : Fin k) => ∑ u, (c a u t : ℂ) * w u
  have prod (a : Fin k) (r : R) (t : Fin k) :
      W (basisElement D t * basisElement D a * r) =
        T a (fun u => W (basisElement D u * r)) t := by
    rw [regular_multiplication,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [smul_mul_assoc,map_zsmul,zsmul_eq_mul]
  have eq : T i (T j y) = z • y := by
    funext t
    have first : T j y = fun u => W (basisElement D u * basisElement D j) := by
      funext u
      simpa only [mul_one] using (prod j 1 u).symm
    rw [first,← prod,mul_assoc]
    change (f (_ * _)).mulVec v l = z * (f (basisElement D t)).mulVec v l
    rw [map_mul,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
    rfl
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [← norm_smul,← eq,Nat.cast_pow,pow_two,mul_assoc]
  exact (table_norm c i (T j y)).trans (mul_le_mul_of_nonneg_left (table_norm c j y) (by positivity))

end Q473Plus.Effect.RankTables
