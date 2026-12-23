import Mathlib
import s06_17200_center

open scoped TensorProduct
noncomputable section
namespace Q473.S06

variable {F K : Type*} [Field F] [NumberField F] [Field K] [CharZero K]

-- K with its F-structure indexed by the embedding.
def AtEmbedding (_σ : F →ₐ[ℚ] K) := K

instance (σ : F →ₐ[ℚ] K) : Field (AtEmbedding σ) := inferInstanceAs (Field K)
instance (σ : F →ₐ[ℚ] K) : Algebra F (AtEmbedding σ) :=
  σ.toRingHom.toAlgebra
instance (σ : F →ₐ[ℚ] K) : Algebra K (AtEmbedding σ) :=
  inferInstanceAs (Algebra K K)
instance (σ : F →ₐ[ℚ] K) : SMulCommClass F K (AtEmbedding σ) where
  smul_comm f k x := by simp only [Algebra.smul_def]; exact mul_left_comm _ _ _

variable (F K) [IsAlgClosed K] (A : Type*) [Ring A] [Algebra ℚ A]
  [Algebra F A] [IsScalarTower ℚ F A]

theorem tower_split :
    ∃ e : (K ⊗[ℚ] A) ≃ₐ[K] (∀ σ : F →ₐ[ℚ] K, AtEmbedding σ ⊗[F] A),
      ∀ (k : K) (a : A) (σ : F →ₐ[ℚ] K),
        e (k ⊗ₜ[ℚ] a) σ = (algebraMap K (AtEmbedding σ) k) ⊗ₜ[F] a := by
  classical
  letI := Fintype.ofFinite (F →ₐ[ℚ] K)
  obtain ⟨c, hc⟩ := Q473.S06.center_split F K
  let r : (F ⊗[ℚ] K) ≃+* (∀ σ : F →ₐ[ℚ] K, AtEmbedding σ) :=
    (Algebra.TensorProduct.comm ℚ F K).toRingEquiv.trans c.toRingEquiv
  have hr (f : F) : r (algebraMap F (F ⊗[ℚ] K) f) =
      algebraMap F (∀ σ : F →ₐ[ℚ] K, AtEmbedding σ) f := by
    funext σ
    change c ((1 : K) ⊗ₜ[ℚ] f) σ = σ f
    rw [hc, one_mul]
  let d : (F ⊗[ℚ] K) ≃ₐ[F] (∀ σ : F →ₐ[ℚ] K, AtEmbedding σ) :=
    AlgEquiv.ofRingEquiv (f := r) hr
  let b := (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ F F A K).symm
  let t := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[F] A) d
  let p := Algebra.TensorProduct.piRight F F A (fun σ : F →ₐ[ℚ] K => AtEmbedding σ)
  let q := AlgEquiv.piCongrRight (fun σ : F →ₐ[ℚ] K =>
    Algebra.TensorProduct.comm F A (AtEmbedding σ))
  let u := (TensorProduct.comm ℚ K A).toAddEquiv.trans
    (b.toAddEquiv.trans ((t.trans (p.trans q)).toRingEquiv.toAddEquiv))
  have hu (k : K) (a : A) (σ : F →ₐ[ℚ] K) :
      u (k ⊗ₜ[ℚ] a) σ = (algebraMap K (AtEmbedding σ) k) ⊗ₜ[F] a := by
    change (d ((1 : F) ⊗ₜ[ℚ] k) σ) ⊗ₜ[F] a = _
    have hd : d ((1 : F) ⊗ₜ[ℚ] k) σ = algebraMap K (AtEmbedding σ) k := by
      change c (k ⊗ₜ[ℚ] (1 : F)) σ = k
      rw [hc, map_one, mul_one]
    rw [hd]
  have hm (x y : K ⊗[ℚ] A) : u (x * y) = u x * u y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [add_mul, map_add, hx, hz]
    | tmul k a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]
      | tmul l a' =>
        funext σ
        simp only [Pi.mul_apply, Algebra.TensorProduct.tmul_mul_tmul, hu, map_mul]
  let v : (K ⊗[ℚ] A) ≃+* (∀ σ : F →ₐ[ℚ] K, AtEmbedding σ ⊗[F] A) :=
    { u with map_mul' := hm }
  have hv (k : K) : v (algebraMap K (K ⊗[ℚ] A) k) =
      algebraMap K (∀ σ : F →ₐ[ℚ] K, AtEmbedding σ ⊗[F] A) k := by
    funext σ
    exact hu k 1 σ
  exact ⟨AlgEquiv.ofRingEquiv (f := v) hv, hu⟩

#print axioms tower_split
end Q473.S06
