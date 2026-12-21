import FactorCount12

namespace Q473Plus.Lie.Primes
open Q473.ModelBridge Q473.Variety Matrix
noncomputable section

variable {n : ℕ} {m d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

def directBlock12 (m : Fin n → ℕ)
    (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Module.End ℂ ((Σ i, Fin (m i) × Fin (d i)) → ℂ) where
  toFun v a := (x a.1).mulVec (fun k => v ⟨a.1,a.2.1,k⟩) a.2.2
  map_add' v w := by
    funext a
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' z v := by
    funext a
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

def directMatrix12 (m : Fin n → ℕ)
    (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
  LinearMap.toMatrix' (directBlock12 m x)

theorem directMatrix12_apply (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (v : (Σ i, Fin (m i) × Fin (d i)) → ℂ) (a : Σ i, Fin (m i) × Fin (d i)) :
    (directMatrix12 m x).mulVec v a =
      (x a.1).mulVec (fun k => v ⟨a.1,a.2.1,k⟩) a.2.2 := by
  change Matrix.toLin' (LinearMap.toMatrix' (directBlock12 m x)) v a = _
  rw [Matrix.toLin'_toMatrix']
  rfl

def directRep12 (m : Fin n → ℕ) :
    (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ]
      Matrix (Σ i, Fin (m i) × Fin (d i)) (Σ i, Fin (m i) × Fin (d i)) ℂ where
  toFun := directMatrix12 m
  map_one' := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext a
    change (directMatrix12 m (d := d) 1).mulVec v a = (1 : Matrix _ _ ℂ).mulVec v a
    rw [directMatrix12_apply, Pi.one_apply, Matrix.one_mulVec, Matrix.one_mulVec]
  map_zero' := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext a
    change (directMatrix12 m (d := d) 0).mulVec v a = (0 : Matrix _ _ ℂ).mulVec v a
    simp only [directMatrix12_apply, Pi.zero_apply, Matrix.zero_mulVec]
  map_add' x y := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext a
    change (directMatrix12 m (x + y)).mulVec v a =
      (directMatrix12 m x + directMatrix12 m y).mulVec v a
    simp only [directMatrix12_apply, Pi.add_apply, Matrix.add_mulVec]
  map_mul' x y := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext a
    change (directMatrix12 m (x * y)).mulVec v a =
      (directMatrix12 m x * directMatrix12 m y).mulVec v a
    simp only [directMatrix12_apply, Pi.mul_apply, ← Matrix.mulVec_mulVec]
  commutes' z := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext a
    change (directMatrix12 m (algebraMap ℂ _ z)).mulVec v a =
      (algebraMap ℂ _ z : Matrix _ _ ℂ).mulVec v a
    simp only [directMatrix12_apply, Algebra.algebraMap_eq_smul_one, Pi.smul_apply,
      Pi.one_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

variable (B : ((Σ i, Fin (m i) × Fin (d i)) → ℂ) ≃ₗ[ℂ] (N → ℂ))

theorem frameInv12 {J : Type} [Fintype J] [DecidableEq J]
    (C : (J → ℂ) ≃ₗ[ℂ] (N → ℂ)) :
    LinearMap.toMatrix' C.toLinearMap * LinearMap.toMatrix' C.symm.toLinearMap = 1 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact LinearMap.ext fun v => C.apply_symm_apply v

def factorRep12 :
    (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ where
  toFun x := LinearMap.toMatrix' B.toLinearMap * directRep12 m x *
    LinearMap.toMatrix' B.symm.toLinearMap
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_one' := by rw [map_one, Matrix.mul_one, frameInv12 B]
  map_mul' x y := by
    have hQP : LinearMap.toMatrix' B.symm.toLinearMap * LinearMap.toMatrix' B.toLinearMap = 1 := frameInv12 B.symm
    rw [map_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (LinearMap.toMatrix' B.symm.toLinearMap)
      (LinearMap.toMatrix' B.toLinearMap), hQP, Matrix.mul_one]
  commutes' z := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, frameInv12 B, Algebra.algebraMap_eq_smul_one]

theorem factor_diag_outer12 {K L : Type} [Field K] [Field L] (f : ℂ →+* L)
    {A : AbelianVariety K} (h : NoGeometricCMFactor A)
    {gX t s deg : Fin n → ℕ}
    (w : ∀ i, FactorWitness A (gX i) (t i) (s i) (deg i))
    (positive : ∀ i, ∃ X : Matrix (Fin (d i)) (Fin (d i)) ℂ, X ≠ 0)
    (copies : ∀ i, Fin (m i) ≃ Fin (t i) × Fin (s i))
    (u v : N → L)
    (hx : vecMulVec u v ∈ Submodule.span L
      (f.mapMatrix '' ((factorRep12 B).range : Set (Matrix N N ℂ)))) :
    vecMulVec u v = 0 := by
  refine factor_count_outer12 f h w positive (factorRep12 B) m copies _ _ (frameInv12 B) ?_ u v hx
  have hQP : LinearMap.toMatrix' B.symm.toLinearMap * LinearMap.toMatrix' B.toLinearMap = 1 := frameInv12 B.symm
  intro x j r k
  change (LinearMap.toMatrix' B.symm.toLinearMap *
    (LinearMap.toMatrix' B.toLinearMap * directMatrix12 m x * LinearMap.toMatrix' B.symm.toLinearMap) *
    LinearMap.toMatrix' B.toLinearMap) ⟨j,r,k⟩ ⟨j,r,k⟩ = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
    Matrix.mul_assoc, hQP, Matrix.mul_one]
  simp [directMatrix12, LinearMap.toMatrix'_apply, directBlock12, Matrix.mulVec,
    dotProduct, Pi.single_apply]

end
end Q473Plus.Lie.Primes

