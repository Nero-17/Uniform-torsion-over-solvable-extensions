import SearchTableCoords

namespace Q473Plus.Effect.FiniteProof

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def multiplyCoordinates (table : Fin m → Fin m → Fin m → K)
    (x y : Fin m → K) : Fin m → K :=
  ∑ i, ∑ j, (x i * y j) • table i j

theorem multiplyCoordinates_correct (b : Module.Basis (Fin m) K L)
    (table : Fin m → Fin m → Fin m → K)
    (ht : ∀ i j, table i j = b.equivFun (b i * b j))
    (x y : Fin m → K) :
    b.equivFun.symm (multiplyCoordinates table x y) =
      b.equivFun.symm x * b.equivFun.symm y := by
  unfold multiplyCoordinates
  simp only [map_sum, map_smul, ht, LinearEquiv.symm_apply_apply]
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul, mul_comm]

theorem tableCoordinates_product [Encodable K] [DecidableEq L]
    (b : Module.Basis (Fin m) K L) (w : Fin m → L) (hw : w = ⇑b)
    (x y : L) :
    multiplyCoordinates (fun i j => (tableCoordinates b w hw (w i * w j)).val)
      (tableCoordinates b w hw x).val (tableCoordinates b w hw y).val =
      (tableCoordinates b w hw (x * y)).val := by
  have h (z : L) : (tableCoordinates b w hw z).val = b.equivFun z :=
    funext (tableCoordinates b w hw z).property
  apply b.equivFun.symm.injective
  rw [multiplyCoordinates_correct b _ (by intro i j; rw [h]; simp [hw]),
    h x, h y, h (x * y)]
  simp

#print axioms tableCoordinates_product
end Q473Plus.Effect.FiniteProof
