import Mathlib

namespace Q473.S08.SubspaceBasis

open Matrix

theorem invariant_coordinates {K J D I : Type*} [Field K]
    [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
    (A : I → Matrix J J K) (C : Submodule K (J → K))
    (b : Module.Basis D K C)
    (h : ∀ i, ∀ x ∈ C, (A i).mulVec x ∈ C) :
    ∃ (P : Matrix J D K) (Q : Matrix D J K) (B : I → Matrix D D K),
      Q * P = 1 ∧ (∀ i, A i * P = P * B i) ∧
      (∀ x : D → K, P.mulVec x = ((∑ d, x d • b d : C) : J → K)) := by
  obtain ⟨g, hg⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
  have left (y : C) : g (y : J → K) = y :=
    DFunLike.congr_fun hg y
  let f : (D → K) →ₗ[K] (J → K) := C.subtype.comp b.equivFun.symm.toLinearMap
  let q : (J → K) →ₗ[K] (D → K) := b.equivFun.toLinearMap.comp g
  let r (i : I) : C →ₗ[K] C := (A i).mulVecLin.restrict (h i)
  let t (i : I) : (D → K) →ₗ[K] (D → K) :=
    b.equivFun.toLinearMap.comp ((r i).comp b.equivFun.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' q,
    fun i => LinearMap.toMatrix' (t i), ?_, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro d
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    change b.equivFun (g ((b.equivFun.symm (Pi.single d 1) : C) : J → K)) = _
    rw [left, LinearEquiv.apply_symm_apply]
  · intro i
    apply Matrix.ext_of_mulVec_single
    intro d
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change _ = ((b.equivFun.symm (b.equivFun (r i (b.equivFun.symm (Pi.single d 1)))) : C) : J → K)
    rw [LinearEquiv.symm_apply_apply] <;> rfl
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change ((b.equivFun.symm x : C) : J → K) = _
    rw [b.equivFun_symm_apply]

end Q473.S08.SubspaceBasis
