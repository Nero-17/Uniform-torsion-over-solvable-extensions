import Mathlib

namespace Q473.CE74.Tensor2267
open scoped TensorProduct
open Matrix

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

def gram {A : Type*} [CommRing A] (v : J → Matrix ι ι A) : Matrix J J A :=
  Matrix.of fun i j => Matrix.trace (v i * v j)

private theorem faithful {K M : Type*} [Field K] [Ring M] [Algebra K M]
    (b : Module.Basis J K M) (ρ : M →ₐ[K] Matrix ι ι K)
    (h : (gram (fun i => ρ (b i))).det ≠ 0) : Function.Injective ρ := by
  let G := gram (fun i => ρ (b i))
  have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr h)
  have test (x : M) (i : J) :
      (G *ᵥ (fun j => b.repr x j)) i = Matrix.trace (ρ (b i) * ρ x) := by
    have expand : ρ x = ∑ j, b.repr x j • ρ (b j) := by
      simpa only [map_sum, map_smul] using (congrArg ρ (b.sum_repr x)).symm
    rw [expand, Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mulVec, dotProduct, G, gram, Matrix.of_apply, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, mul_comm]
  intro x y e
  have eq : (fun j => b.repr x j) = (fun j => b.repr y j) := by
    apply Matrix.mulVec_injective_of_isUnit hu
    funext i
    rw [test, test, e]
  exact b.repr.injective (Finsupp.ext fun j => congrFun eq j)

theorem tensor_repr {O : Type*} [CommRing O] [IsDomain O]
    (K : Type*) [Field K] [Algebra O K] [FaithfulSMul O K]
    (R : Subalgebra O (Matrix ι ι O)) (b : Module.Basis J O R)
    (h : (gram (fun i => (b i).val)).det ≠ 0) :
    ∃ ρ : K ⊗[O] R →ₐ[K] Matrix ι ι K,
      (∀ (c : K) (r : R), ρ (c ⊗ₜ[O] r) = c • r.val.map (algebraMap O K)) ∧
      Function.Injective ρ ∧
      (gram (fun i => ρ (1 ⊗ₜ[O] b i))).det =
        algebraMap O K (gram (fun i => (b i).val)).det ∧
      (gram (fun i => ρ (1 ⊗ₜ[O] b i))).det ≠ 0 := by
  let f : R →ₐ[O] Matrix ι ι K :=
    (Algebra.ofId O K).mapMatrix.comp R.val
  let ρ := AlgHom.liftEquiv O K R (Matrix ι ι K) f
  have eval (c : K) (r : R) :
      ρ (c ⊗ₜ[O] r) = c • r.val.map (algebraMap O K) := rfl
  let D := gram (fun i => (b i).val)
  let E := gram (fun i => ρ (1 ⊗ₜ[O] b i))
  have ge : E = (algebraMap O K).mapMatrix D := by
    ext i j
    change Matrix.trace (ρ (1 ⊗ₜ[O] b i) * ρ (1 ⊗ₜ[O] b j)) =
      algebraMap O K (Matrix.trace ((b i).val * (b j).val))
    rw [eval, eval, one_smul, one_smul, AddMonoidHom.map_trace]
    exact congrArg Matrix.trace (map_mul (algebraMap O K).mapMatrix (b i).val (b j).val).symm
  have de : E.det = algebraMap O K D.det := by rw [ge, RingHom.map_det]
  have nz : E.det ≠ 0 := by
    rw [de]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h
  refine ⟨ρ, eval, faithful (b.baseChange K) ρ ?_, de, nz⟩
  simpa only [Module.Basis.baseChange_apply] using nz

end Q473.CE74.Tensor2267
#print axioms Q473.CE74.Tensor2267.tensor_repr
