import Q473Plus.Effect.RegularRadical
import Q473.Main.OrderTheorem

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
open scoped TensorProduct

theorem sandwich_semisimple {A : Type} [Ring A] [IsSemisimpleRing A] (x : A) :
    ∃ y : A, x * y * x = x := by
  let U := (LinearMap.mulRight A x).range
  obtain ⟨V,h⟩ := exists_isCompl U
  let π := U.projectionOnto V h
  obtain ⟨y,hy⟩ := (π 1).property
  have hx : x ∈ U := ⟨1,one_mul _⟩
  have hp : π x = ⟨x,hx⟩ := Submodule.projectionOnto_apply_left h ⟨x,hx⟩
  refine ⟨y,?_⟩
  change y * x = (π 1).val at hy
  rw [mul_assoc,hy]
  change (x • π 1).val = x
  rw [← map_smul, smul_eq_mul, mul_one,hp]

theorem sandwich_order {R : Type} [Ring R] [Module.Free ℤ R]
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)] (x : R) :
    ∃ (y : R) (n : ℕ), 0 < n ∧ x*y*x = n • x := by
  let f : R →ₐ[ℤ] ℚ ⊗[ℤ] R := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective ℤ ℚ)
  obtain ⟨z,hz⟩ := sandwich_semisimple (f x)
  obtain ⟨⟨y,d⟩,hd⟩ :=
    IsLocalizedModule.surj (Submonoid.pos ℤ) (TensorProduct.mk ℤ ℚ R 1) z
  have hp : (0 : ℤ) < d.val := d.property
  have hy : f y = d.val.toNat • z := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg hp.le]
    exact hd.symm
  refine ⟨y,d.val.toNat,by omega,hinj ?_⟩
  rw [map_mul,map_mul,map_nsmul,hy,mul_smul_comm,smul_mul_assoc,hz]

theorem trace_scaled_projection {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (n : ℕ) (hn : 0 < n) (h : M*M = n • M) (ht : M.trace = 0) : M = 0 := by
  let A := (Int.castRingHom ℚ).mapMatrix M
  have ha : A*A = (n : ℚ) • A := by
    unfold A
    rw [← map_mul,h,map_nsmul,Nat.cast_smul_eq_nsmul]
  have tr : A.trace = 0 := by
    have t := congrArg (Int.castRingHom ℚ) ht
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, map_zero] at t
    exact t
  let B := (n : ℚ)⁻¹ • A
  have hb : B * B = B := by
    unfold B
    rw [smul_mul_assoc,mul_smul_comm,ha,inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)]
  have hi : IsIdempotentElem (Matrix.toLin' B) := by
    change (Matrix.toLin' B).comp (Matrix.toLin' B) = _
    rw [← Matrix.toLin'_mul,hb]
  have hz : B = 0 := Matrix.toLin'.injective (by
    rw [map_zero]
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi
    rw [Matrix.trace_toLin'_eq,show B = (n : ℚ)⁻¹ • A from rfl, Matrix.trace_smul,tr,smul_zero])
  have hA : A = 0 := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (by exact_mod_cast hn.ne'))
  ext i j
  have hm : (M i j : ℚ) = 0 := congrArg (fun m : Matrix (Fin k) (Fin k) ℚ => m i j) hA
  exact_mod_cast hm

theorem semisimple_table_nondegenerate {R : Type} [Ring R] [Module.Free ℤ R]
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)] {k : ℕ} (D : Coordinates (1 : R) k) :
    (tableTrace (regularCoefficients D)).det ≠ 0 := by
  intro h
  obtain ⟨c,hc,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let x := D.decode c
  obtain ⟨y,n,hn,hxy⟩ := sandwich_order x
  have hm : D.action (x*y) * D.action (x*y) = n • D.action (x*y) := by
    rw [← action_product,← mul_assoc,hxy,smul_mul_assoc]
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply, Matrix.smul_mulVec]
    apply decode_inj D
    rw [D.right,map_nsmul,D.right,mul_smul_comm]
  have hz := trace_scaled_projection _ n hn hm (trace_kernel D c ker y)
  have h0 : x*y = 0 := by
    have hp := D.right (D.encode 1) (x*y)
    rw [hz,Matrix.zero_mulVec,map_zero,D.project,one_mul,one_mul] at hp
    exact hp.symm
  rw [h0,zero_mul] at hxy
  rw [← natCast_zsmul] at hxy
  have hx : x = 0 := (smul_eq_zero.mp hxy.symm).resolve_left (by exact_mod_cast hn.ne')
  exact hc (by rw [← D.roundtrip c,show D.decode c = 0 from hx,map_zero])

end Q473Plus.Effect.RankTables
