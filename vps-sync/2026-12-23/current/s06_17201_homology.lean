import s06_17201_conditional

noncomputable section
open TensorProduct Module
namespace Q473.CE74.Homology17201
open Columns17201

-- The algebra structure on K is the single chosen embedding throughout.
variable {F K D H : Type*} [Field F] [Field K] [Algebra F K]
    [DivisionRing D] [Algebra F D] [AddCommGroup H] [Module D H] [Module F H]
    [IsScalarTower F D H] {m s t : ℕ}

def native (F H : Type*) [Field F] [Algebra F D] [AddCommGroup H]
    [Module D H] [Module F H] [IsScalarTower F D H]
    (A : Matrix (Fin m) (Fin m) D) :
    Module.End F (Fin m → H) where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← IsScalarTower.algebraMap_smul D r (x j),
      ← IsScalarTower.algebraMap_smul D r (A i j • x j),
      ← mul_smul, ← mul_smul, Algebra.commutes]

variable (b : Basis (Fin t) D H)
    (e : (K ⊗[F] D) ≃ₐ[K] Matrix (Fin s) (Fin s) K)

def coords (m : ℕ) : (Fin m → H) ≃ₗ[D] (Fin t → Fin m → D) where
  toFun x a i := b.equivFun (x i) a
  invFun y i := b.equivFun.symm (fun a => y a i)
  left_inv x := by funext i; exact b.equivFun.symm_apply_apply (x i)
  right_inv y := by funext a i; exact congrFun (b.equivFun.apply_symm_apply (fun c => y c i)) a
  map_add' x y := by funext a i; simp
  map_smul' r x := by funext a i; simp

def blocks (m : ℕ) : (K ⊗[F] (Fin m → H)) ≃ₗ[K]
    (Fin t → Fin m → Matrix (Fin s) (Fin s) K) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl K K)
    ((coords b m).restrictScalars F)) ≪≫ₗ
  TensorProduct.piRight F K K (fun _ : Fin t => Fin m → D) ≪≫ₗ
  LinearEquiv.piCongrRight (fun _ : Fin t =>
    TensorProduct.piRight F K K (fun _ : Fin m => D) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ : Fin m => e.toLinearEquiv))

theorem blocks_pure (r : K) (x : Fin m → H) (a : Fin t) (i : Fin m) :
    blocks b e m (r ⊗ₜ[F] x) a i = e (r ⊗ₜ[F] b.equivFun (x i) a) := by
  rfl

def splitMatrix (A : Matrix (Fin m) (Fin m) D) :
    Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K) :=
  Matrix.of fun i j => e ((1 : K) ⊗ₜ[F] A i j)

theorem blocks_action (A : Matrix (Fin m) (Fin m) D)
    (z : K ⊗[F] (Fin m → H)) (a : Fin t) :
    blocks b e m ((native F H A).baseChange K z) a =
      (splitMatrix e A).mulVec (blocks b e m z a) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, Matrix.mulVec_add, hx, hy]
  | tmul r x =>
    funext i
    rw [LinearMap.baseChange_tmul, blocks_pure]
    change e (r ⊗ₜ[F] b.equivFun (∑ j, A i j • x j) a) =
      ∑ j, e ((1 : K) ⊗ₜ[F] A i j) * blocks b e m (r ⊗ₜ[F] x) a j
    rw [map_sum, Finset.sum_apply, TensorProduct.tmul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [blocks_pure, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      map_smul, Pi.smul_apply, smul_eq_mul]

def homology (m : ℕ) : (K ⊗[F] (Fin m → H)) ≃ₗ[K]
    (Fin t × Fin s → Fin m × Fin s → K) :=
  blocks b e m ≪≫ₗ columns

theorem homology_columns (A : Matrix (Fin m) (Fin m) D)
    (z : K ⊗[F] (Fin m → H)) :
    Fintype.card (Fin t × Fin s) = t * s ∧
    Fintype.card (Fin m × Fin s) = m * s ∧
    ∀ c : Fin t × Fin s, homology b e m ((native F H A).baseChange K z) c =
      (flatten (splitMatrix e A)).mulVec (homology b e m z c) := by
  obtain ⟨ht, hm, h⟩ := standard_columns (splitMatrix e A) (blocks b e m z)
  refine ⟨ht, hm, ?_⟩
  intro c
  change columns (blocks b e m ((native F H A).baseChange K z)) c = _
  rw [show blocks b e m ((native F H A).baseChange K z) =
      (fun a => (splitMatrix e A).mulVec (blocks b e m z a)) from
    funext (blocks_action b e A z)]
  exact h c

#print axioms homology_columns
end Q473.CE74.Homology17201
