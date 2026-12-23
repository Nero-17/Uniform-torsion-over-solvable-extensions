import s05_delta_pair_b
import s05_delta_bridge_cast
import s05_delta_bridge_index
import s05_delta_bridge_power

open Module Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace Q473.CE74

theorem delta_exact_trace {m n : ℕ} {P : ℝ} (hm : 1 ≤ m) (hn : n ≤ 4*m^2)
    (hP : 1 ≤ P) {M E : Type*} [AddCommGroup M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = n) (b : Basis (Fin n) ℤ M)
    (D : Matrix (Fin n) (Fin n) ℤ) (S : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (f : M →ₗ[ℤ] E)
    (hb : ∀ i j, ⟪f (b i), f (b j)⟫ = ((D * S.val) i j : ℝ))
    (w : Fin n → M) (hw : LinearIndependent ℤ w)
    (hs : ∀ i, ‖f (w i)‖ ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4*m^2-1))) :
    (↑|D.det| : ℝ) ≤ (2 * (m : ℝ) * P ^ (4 * (4*m^2-1))) ^ (4*m^2) := by
  let N := Submodule.span ℤ (Set.range w)
  let c : Basis (Fin n) ℤ N := Basis.span hw
  let C := b.toMatrix (N.subtype ∘ c)
  let v := f ∘ w
  have expand (i : Fin n) : v i = ∑ k, (C k i : ℝ) • f (b k) := by
    have hc (k : Fin n) : C k i = b.repr (w i) k := by
      simp [C, Basis.toMatrix_apply, c, N]
    simp_rw [hc, Int.cast_smul_eq_zsmul, ← map_zsmul]
    rw [← map_sum]
    rw [b.sum_repr]
    rfl
  have pair (i j : Fin n) : ⟪v i, v j⟫ =
      ((∑ k, ∑ l, C k i * D k l * (S.val * C) l j : ℤ) : ℝ) := by
    have regroup (k : Fin n) :
        (∑ l, C k i * D k l * (S.val * C) l j) =
          C k i * ((D * S.val) * C) k j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply (M := D) (N := S.val * C), Finset.mul_sum]
      simp only [mul_assoc]
    simp_rw [regroup]
    rw [expand i, expand j]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hb, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply (M := D * S.val) (N := C), Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Int.cast_mul]
    ring
  have hg := DeltaBridgeCast.gram_det_cast D S.val C v pair
  have ht : |(Cᵀ * D * (S.val * C)).det| =
      |D.det| * (Nat.card (M ⧸ N) : ℤ)^2 :=
    DeltaPairB.star_trace_det b N c D S
  rw [ht, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hg
  let R := max 1 (Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4*m^2-1)))
  have hR : 1 ≤ R := le_max_left _ _
  have hdim : finrank ℝ E = Fintype.card (Fin n) := by simpa using hd
  let e : OrthonormalBasis (Fin n) ℝ E := gramSchmidtOrthonormalBasis hdim v
  letI : Fact (finrank ℝ E = n) := ⟨hd⟩
  let o := e.toBasis.orientation
  have hv : |e.toBasis.det v| ≤ R^n := by
    rw [← o.volumeForm_robust' e v]
    refine (o.abs_volumeForm_apply_le v).trans ?_
    calc
      _ ≤ ∏ _i : Fin n, R := Finset.prod_le_prod₀ (fun i _ => norm_nonneg (v i))
        (fun i _ => (hs i).trans (le_max_right _ _))
      _ = _ := by simp
  have gram : Matrix.gram ℝ v = (e.toBasis.toMatrix v)ᴴ * e.toBasis.toMatrix v := by
    rw [Matrix.gram_eq_conjTranspose_mul e v]
    have he : e.toBasis.toMatrix v = Matrix.of (fun i j => e.repr (v j) i) := by
      ext i j
      simp [Basis.toMatrix_apply]
    rw [he]
  calc
    _ ≤ (↑|D.det| : ℝ) * (Nat.card (M ⧸ N) : ℝ)^2 :=
      DeltaBridgeIndex.le_mul_index_sq b N c _ (by positivity)
    _ = |(Matrix.gram ℝ v).det| := hg.symm
    _ = |e.toBasis.det v|^2 := by
      rw [gram, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial,
        abs_mul, Basis.det_apply, sq]
    _ ≤ (R^n)^2 := pow_le_pow_left₀ (abs_nonneg _) hv _
    _ = R^(n*2) := (pow_mul _ _ _).symm
    _ ≤ R^(8*m^2) := pow_le_pow_right₀ hR (by omega)
    _ = _ := Q473.Delta.bridge_power m P hm hP

end Q473.CE74
