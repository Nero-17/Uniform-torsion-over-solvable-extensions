import Mathlib

namespace Q473Plus.Effect.Coleman
open Matrix Module
open scoped MatrixOrder

theorem rational_isometric_embedding {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℚ R] [FiniteDimensional ℚ R] (T : R →+ R →+ ℝ)
    (symm : ∀ x y, T x y = T y x) (sq : ∀ x, T x x = ‖x‖^2) :
    ∃ f : R →+ EuclideanSpace ℝ (Fin (Module.finrank ℚ R)), ∀ x, ‖f x‖ = ‖x‖ := by
  let n := finrank ℚ R
  let b := Module.finBasis ℚ R
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => T (b i) (b j)
  let cast : (Fin n → ℚ) → (Fin n → ℝ) := fun x i => (x i : ℝ)
  have form (x : Fin n → ℚ) :
      cast x ⬝ᵥ (A *ᵥ cast x) = ‖∑ i, x i • b i‖^2 := by
    rw [← sq,map_sum (T _) ]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [map_rat_smul (T _),Rat.smul_def,symm _ (b i),map_sum]
    change _ * (∑ j, A i j * cast x j) = _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_rat_smul,Rat.smul_def,mul_comm]
    rfl
  have ps : A.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,?_⟩
    · ext i j
      exact symm (b j) (b i)
    intro v
    rw [star_trivial]
    have hd : DenseRange cast := DenseRange.piMap
      (f := fun _ : Fin n => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
    refine hd.induction_on (p := fun w => 0 ≤ w ⬝ᵥ (A *ᵥ w)) v ?_ ?_
    · apply isClosed_le continuous_const
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    · intro x
      rw [form]
      exact sq_nonneg _
  let B := CFC.sqrt A
  have bt : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have bb : B * B = A := CFC.sqrt_mul_sqrt_self A ps.nonneg
  let u : R →+ (Fin n → ℝ) := {
    toFun x := cast (fun i => b.repr x i)
    map_zero' := by ext; simp [cast]
    map_add' := by intros; ext; simp [cast] }
  let f : R →+ EuclideanSpace ℝ (Fin n) := {
    toFun x := WithLp.toLp 2 (B *ᵥ u x)
    map_zero' := by simp
    map_add' := by intros; simp [Matrix.mulVec_add] }
  refine ⟨f,fun x => ?_⟩
  have h : ‖f x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
    change (B *ᵥ u x) ⬝ᵥ (B *ᵥ u x) = _
    have mv : u x ᵥ* B = B *ᵥ u x := by simpa only [bt] using Matrix.vecMul_transpose B (u x)
    conv_lhs => lhs; rw [← mv]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,bb]
    have hh := form (fun i => b.repr x i)
    have hr : (∑ i : Fin n, b.repr x i • b i) = x := b.sum_repr x
    rw [hr,pow_two] at hh
    exact hh
  nlinarith [norm_nonneg (f x),norm_nonneg x]

end Q473Plus.Effect.Coleman
