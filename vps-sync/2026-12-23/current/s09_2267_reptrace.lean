import Mathlib

namespace Q473.RepTrace2267
open Matrix

variable {K ι J : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J] (A : Subalgebra K (Matrix ι ι K))

theorem radical_trace (x : A) (hx : x ∈ Ring.jacobson A) (y : A) :
    Matrix.trace ((x : Matrix ι ι K) * (y : Matrix ι ι K)) = 0 := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hn : IsNilpotent (x * y) := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
    refine ⟨n, ?_⟩
    have hz := Ideal.pow_mem_pow ((Ring.jacobson A).mul_mem_right y hx) n
    rw [hn] at hz
    exact hz
  let e := Pi.basisFun K ι
  let E := LinearMap.toMatrixAlgEquiv e
  have h := isNilpotent_iff_eq_zero.mp
    (LinearMap.isNilpotent_trace_of_isNilpotent ((hn.map A.val).map E.symm))
  rw [LinearMap.trace_eq_matrix_trace K e] at h
  change Matrix.trace (E (E.symm (A.val (x * y)))) = 0 at h
  rw [E.apply_symm_apply, map_mul] at h
  exact h

theorem semisimple (b : Module.Basis J K A)
    (hd : (Matrix.of fun i j => Matrix.trace
      ((b i : Matrix ι ι K) * (b j : Matrix ι ι K))).det ≠ 0) :
    IsSemisimpleRing A := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  let G : Matrix J J K := Matrix.of fun i j =>
    Matrix.trace ((b i : Matrix ι ι K) * (b j : Matrix ι ι K))
  have hu : IsUnit Gᵀ.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr hd
  have hz : Gᵀ *ᵥ (fun i => b.repr x i) = 0 := by
    funext j
    let L : A →ₗ[K] K :=
      { toFun := fun z => Matrix.trace (A.val z * A.val (b j))
        map_add' := by
          intro u v
          rw [map_add, add_mul, Matrix.trace_add]
        map_smul' := by
          intro a u
          rw [map_smul, smul_mul_assoc, Matrix.trace_smul]
          rfl }
    have h : L x = 0 := radical_trace A x hx (b j)
    have hs := congrArg L (b.sum_repr x)
    rw [map_sum, h] at hs
    simp only [map_smul, smul_eq_mul] at hs
    change (∑ i, L (b i) * b.repr x i) = 0
    simpa only [mul_comm] using hs
  have hv : (fun i => b.repr x i) = (0 : J → K) := by
    calc
      _ = Gᵀ⁻¹ *ᵥ (Gᵀ *ᵥ (fun i => b.repr x i)) := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      _ = 0 := by rw [hz, mulVec_zero]
  apply b.repr.injective
  ext i
  rw [map_zero]
  exact congrFun hv i

end Q473.RepTrace2267

#print axioms Q473.RepTrace2267.semisimple
