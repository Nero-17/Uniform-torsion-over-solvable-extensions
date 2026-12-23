import Mathlib

namespace ActualImage2267
open scoped TensorProduct
noncomputable section

variable {O K L ι : Type*} [CommRing O] [IsDomain O] [Field K] [Field L]
    [Algebra O K] [Algebra O L] [Algebra K L] [IsScalarTower O K L]
    [Fintype ι] [DecidableEq ι]

theorem entries (M : Matrix ι ι K) (i j : ι) :
    LinearMap.toMatrixAlgEquiv ((Pi.basisFun K ι).baseChange L)
      ((Matrix.toLinAlgEquiv' M).baseChange L) i j = algebraMap K L (M i j) := by
  let b := (Pi.basisFun K ι).baseChange L
  change LinearMap.toMatrix b b ((Matrix.toLinAlgEquiv' M).baseChange L) i j = _
  unfold b
  rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one,
      Pi.basisFun_repr, Pi.basisFun_apply]
  exact congrArg (algebraMap K L) (congrFun (Matrix.mulVec_single_one M j) i)

theorem actual_image (R : Subalgebra O (Matrix ι ι O))
    (ρK : K ⊗[O] R →ₐ[K] Matrix ι ι K)
    (ρL : L ⊗[O] R →ₐ[L] Matrix ι ι L)
    (hK : ∀ (a : K) (r : R) i j, ρK (a ⊗ₜ[O] r) i j = a * algebraMap O K (r.val i j))
    (hL : ∀ (a : L) (r : R) i j, ρL (a ⊗ₜ[O] r) i j = a * algebraMap O L (r.val i j)) :
    let E := ρK.range.map Matrix.toLinAlgEquiv'.toAlgHom
    (Algebra.adjoin L (Set.range fun a : E => a.val.baseChange L)).map (LinearMap.toMatrixAlgEquiv
      ((Pi.basisFun K ι).baseChange L)).toAlgHom = ρL.range := by
  intro E
  let T := (LinearMap.toMatrixAlgEquiv ((Pi.basisFun K ι).baseChange L)).toAlgHom
  let A := (Algebra.adjoin L (Set.range fun a : E => a.val.baseChange L)).map T
  have coord (M : Matrix ι ι K) (i j : ι) :
      T ((Matrix.toLinAlgEquiv' M).baseChange L) i j = algebraMap K L (M i j) :=
    entries M i j
  have pureK (a : K) (r : R) :
      T ((Matrix.toLinAlgEquiv' (ρK (a ⊗ₜ[O] r))).baseChange L) =
        ρL ((algebraMap K L a) ⊗ₜ[O] r) := by
    ext i j
    rw [coord, hK, map_mul, hL, IsScalarTower.algebraMap_apply O K L]
  have gen (z : K ⊗[O] R) :
      T ((Matrix.toLinAlgEquiv' (ρK z)).baseChange L) ∈ ρL.range := by
    induction z using TensorProduct.induction_on with
    | zero =>
      have hz : T ((Matrix.toLinAlgEquiv' (ρK 0)).baseChange L) = 0 := by
        ext i j
        rw [coord, map_zero, Matrix.zero_apply, map_zero, Matrix.zero_apply]
      rw [hz]
      exact ρL.range.zero_mem
    | tmul a r => exact ⟨_, (pureK a r).symm⟩
    | add x y hx hy =>
      have hadd : T ((Matrix.toLinAlgEquiv' (ρK (x+y))).baseChange L) =
          T ((Matrix.toLinAlgEquiv' (ρK x)).baseChange L) +
          T ((Matrix.toLinAlgEquiv' (ρK y)).baseChange L) := by
        ext i j
        rw [coord, Matrix.add_apply, coord, coord, map_add ρK, Matrix.add_apply, map_add]
      rw [hadd]
      exact ρL.range.add_mem hx hy
  change A = ρL.range
  apply le_antisymm
  · have le : Algebra.adjoin L (Set.range fun a : E => a.val.baseChange L) ≤ ρL.range.comap T := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      change T (a.val.baseChange L) ∈ ρL.range
      obtain ⟨M, hM, he⟩ := a.property
      obtain ⟨z, rfl⟩ := hM
      rw [← he]
      exact gen z
    rintro _ ⟨x, hx, rfl⟩
    exact le hx
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact A.zero_mem
    | add x y hx hy => rw [map_add]; exact A.add_mem hx hy
    | tmul a r =>
      let M := ρK ((1 : K) ⊗ₜ[O] r)
      have hm : Matrix.toLinAlgEquiv' M ∈ E := ⟨M, ⟨(1 : K) ⊗ₜ[O] r, rfl⟩, rfl⟩
      have h : T ((Matrix.toLinAlgEquiv' M).baseChange L) ∈ A :=
        ⟨_, Algebra.subset_adjoin ⟨⟨_, hm⟩, rfl⟩, rfl⟩
      have eq : ρL (a ⊗ₜ[O] r) = a • T ((Matrix.toLinAlgEquiv' M).baseChange L) := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, coord, M, hK, hL, one_mul,
          IsScalarTower.algebraMap_apply O K L]
      change ρL (a ⊗ₜ[O] r) ∈ A
      rw [eq]
      exact A.toSubmodule.smul_mem a h

end
end ActualImage2267
#print axioms ActualImage2267.actual_image
