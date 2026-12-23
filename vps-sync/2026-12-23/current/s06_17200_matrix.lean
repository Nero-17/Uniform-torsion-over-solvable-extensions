import Mathlib
import s06_17200_split

open scoped TensorProduct
open TensorProduct

namespace Q473.S06_17200

/-- Scalar extension commutes with square matrices, including the empty matrix. -/
theorem matrix_base_change (F D K : Type*) [Field F] [DivisionRing D] [Field K]
    [Algebra F D] [Algebra F K] [FiniteDimensional F D] (m : ℕ) :
    ∃ T : (K ⊗[F] Matrix (Fin m) (Fin m) D) ≃ₐ[K]
        Matrix (Fin m) (Fin m) (K ⊗[F] D),
      ∀ (k : K) (A : Matrix (Fin m) (Fin m) D) i j,
        T (k ⊗ₜ[F] A) i j = k ⊗ₜ[F] A i j := by
  let r : D →ₐ[F] (K ⊗[F] D) := Algebra.TensorProduct.includeRight
  let g : Matrix (Fin m) (Fin m) D →ₐ[F] Matrix (Fin m) (Fin m) (K ⊗[F] D) :=
    r.mapMatrix
  let f := AlgHom.liftEquiv F K _ _ g
  have entry (k : K) (A : Matrix (Fin m) (Fin m) D) (i j : Fin m) :
      f (k ⊗ₜ[F] A) i j = k ⊗ₜ[F] A i j := by
    change k • ((1 : K) ⊗ₜ[F] A i j) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have surj : Function.Surjective f := by
    intro B
    induction B using Matrix.induction_on' with
    | h_zero => exact ⟨0, map_zero f⟩
    | h_add B C hB hC =>
      obtain ⟨b, rfl⟩ := hB
      obtain ⟨c, rfl⟩ := hC
      exact ⟨b + c, map_add f b c⟩
    | h_std_basis i j x =>
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, ha, hb, Matrix.single_add]⟩
      | tmul k d =>
        refine ⟨k ⊗ₜ[F] Matrix.single i j d, ?_⟩
        apply Matrix.ext
        intro a b
        rw [entry, Matrix.single_apply, Matrix.single_apply]
        split <;> simp
  have dim : Module.finrank K (K ⊗[F] Matrix (Fin m) (Fin m) D) =
      Module.finrank K (Matrix (Fin m) (Fin m) (K ⊗[F] D)) := by
    simp only [Module.finrank_baseChange, Module.finrank_matrix]
  have inj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) dim).mpr surj
  exact ⟨AlgEquiv.ofBijective f ⟨inj, surj⟩, entry⟩

/-- One splitting of the division algebra determines every block simultaneously. -/
theorem matrix_split_extension {F D K : Type*} [Field F] [NumberField F]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [Field K] [CharZero K] [IsAlgClosed K] (σ : F →ₐ[ℚ] K)
    {s : ℕ} (hd : Module.finrank F D = s ^ 2) (m : ℕ) :
    letI : Algebra F K := σ.toRingHom.toAlgebra
    ∃ (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin s) (Fin s) K)
      (T : (K ⊗[F] Matrix (Fin m) (Fin m) D) ≃ₐ[K]
        Matrix (Fin m) (Fin m) (K ⊗[F] D))
      (U : (K ⊗[F] Matrix (Fin m) (Fin m) D) ≃ₐ[K]
        Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K)),
      U = T.trans e.mapMatrix ∧
      ∀ (k : K) (A : Matrix (Fin m) (Fin m) D) i j,
        T (k ⊗ₜ[F] A) i j = k ⊗ₜ[F] A i j ∧
        U (k ⊗ₜ[F] A) i j = e (k ⊗ₜ[F] A i j) := by
  letI : Algebra F K := σ.toRingHom.toAlgebra
  obtain ⟨e⟩ := Q473.S06_17200.split_extension (D := D) σ hd
  obtain ⟨T, ht⟩ := matrix_base_change F D K m
  refine ⟨e, T, T.trans e.mapMatrix, rfl, ?_⟩
  intro k A i j
  exact ⟨ht k A i j, congrArg e (ht k A i j)⟩

#print axioms matrix_base_change
#print axioms matrix_split_extension
end Q473.S06_17200
