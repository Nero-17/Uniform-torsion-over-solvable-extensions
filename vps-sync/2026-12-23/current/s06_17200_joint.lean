import s06_17200_tower
import s06_17200_matrix

open scoped TensorProduct
open Q473.S06
namespace Q473.S06_17200

private theorem flat_blocks (K : Type*) [Field K] (m s : ℕ) :
    ∃ b : Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K) ≃ₐ[K]
        Matrix (Fin m × Fin s) (Fin m × Fin s) K,
      ∀ X i j a c, b X (i,a) (j,c) = X i j a c := by
  let r : Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K) ≃+*
        Matrix (Fin m × Fin s) (Fin m × Fin s) K := {
    toFun := fun X => Matrix.of fun i j => X i.1 j.1 i.2 j.2
    invFun := fun Y => Matrix.of fun i j => Matrix.of fun a c => Y (i,a) (j,c)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_mul' := by
      intro X Y
      apply Matrix.ext
      rintro ⟨i,a⟩ ⟨j,c⟩
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type] }
  have hr (k : K) : r (algebraMap K _ k) = algebraMap K _ k := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h (X : Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K)) :
        r (k • X) = k • r X := rfl
    rw [h, map_one]
  exact ⟨AlgEquiv.ofRingEquiv (f := r) hr, fun _ _ _ _ _ => rfl⟩

variable (F K D : Type*) [Field F] [NumberField F] [Field K] [CharZero K]
    [IsAlgClosed K] [DivisionRing D] [Algebra ℚ D] [Algebra F D]
    [IsScalarTower ℚ F D] [Algebra.IsCentral F D] [FiniteDimensional F D]

theorem joint (m s : ℕ) (hd : Module.finrank F D = s ^ 2) :
    ∃ (e : ∀ σ : F →ₐ[ℚ] K, (AtEmbedding σ ⊗[F] D) ≃ₐ[K] Matrix (Fin s) (Fin s) K)
      (T : (K ⊗[ℚ] Matrix (Fin m) (Fin m) D) ≃ₐ[K]
        (∀ _σ : F →ₐ[ℚ] K, Matrix (Fin m × Fin s) (Fin m × Fin s) K)),
      ∀ (k : K) (A : Matrix (Fin m) (Fin m) D) (σ : F →ₐ[ℚ] K) i j a c,
        T (k ⊗ₜ[ℚ] A) σ (i,a) (j,c) =
          e σ ((algebraMap K (AtEmbedding σ) k) ⊗ₜ[F] A i j) a c := by
  classical
  obtain ⟨t, ht⟩ := tower_split F K (Matrix (Fin m) (Fin m) D)
  obtain ⟨b, hb⟩ := flat_blocks K m s
  have per (σ : F →ₐ[ℚ] K) :
      ∃ (e : (AtEmbedding σ ⊗[F] D) ≃ₐ[K] Matrix (Fin s) (Fin s) K)
        (v : (AtEmbedding σ ⊗[F] Matrix (Fin m) (Fin m) D) ≃ₐ[K]
          Matrix (Fin m × Fin s) (Fin m × Fin s) K),
        ∀ (k : K) (A : Matrix (Fin m) (Fin m) D) i j a c,
          v ((algebraMap K (AtEmbedding σ) k) ⊗ₜ[F] A) (i,a) (j,c) =
            e ((algebraMap K (AtEmbedding σ) k) ⊗ₜ[F] A i j) a c := by
    letI : Algebra F K := σ.toRingHom.toAlgebra
    obtain ⟨e, _, u, _, hu⟩ := matrix_split_extension (D := D) σ hd m
    let e' : (AtEmbedding σ ⊗[F] D) ≃ₐ[K] Matrix (Fin s) (Fin s) K :=
      AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun k => e.commutes k)
    let u' : (AtEmbedding σ ⊗[F] Matrix (Fin m) (Fin m) D) ≃ₐ[K]
        Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K) :=
      AlgEquiv.ofRingEquiv (f := u.toRingEquiv) (fun k => u.commutes k)
    refine ⟨e', u'.trans b, ?_⟩
    intro k A i j a c
    rw [AlgEquiv.trans_apply, hb]
    exact congrArg (fun X : Matrix (Fin s) (Fin s) K => X a c) (hu k A i j).2
  choose e v hv using per
  refine ⟨e, t.trans (AlgEquiv.piCongrRight v), ?_⟩
  intro k A σ i j a c
  change v σ (t (k ⊗ₜ[ℚ] A) σ) (i,a) (j,c) = _
  rw [ht, hv]

#print axioms joint
end Q473.S06_17200
