import Mathlib

namespace Q473.Table2267
open Module

variable {L A B I J : Type*} [Field L] [Ring A] [Ring B]
  [Algebra L A] [Algebra L B] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

private theorem entry_iff (a : Basis I L A) (b : Basis J L B)
    (ι : A →ₗ[L] B) (i j : I) (t : J) :
    b.repr (ι (a i * a j)) t = b.repr (ι (a i) * ι (a j)) t ↔
    (∑ k, a.repr (a i * a j) k * b.repr (ι (a k)) t) =
      ∑ u, ∑ v, b.repr (ι (a i)) u *
        (b.repr (ι (a j)) v * b.repr (b u * b v) t) := by
  let c : B →ₗ[L] L := (Finsupp.lapply t).comp b.repr.toLinearMap
  have source (x : A) :
      c (ι x) = ∑ k, a.repr x k * c (ι (a k)) := by
    calc
      _ = c (ι (∑ k, a.repr x k • a k)) := by rw [a.sum_repr]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have target (x y : B) :
      c (x * y) = ∑ u, ∑ v, b.repr x u * (b.repr y v * c (b u * b v)) := by
    calc
      _ = c ((∑ u, b.repr x u • b u) * (∑ v, b.repr y v • b v)) := by
        rw [b.sum_repr, b.sum_repr]
      _ = _ := by
        rw [Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change c (ι (a i * a j)) = c (ι (a i) * ι (a j)) ↔ _
  rw [source, target] <;> rfl

theorem table_equiv (a : Basis I L A) (b : Basis J L B)
    (P : Matrix J I L) (Q : Matrix I J L) :
    (∃ e : A ≃ₐ[L] B, LinearMap.toMatrix a b e.toLinearEquiv.toLinearMap = P ∧
      LinearMap.toMatrix b a e.symm.toLinearEquiv.toLinearMap = Q) ↔
    P * Q = 1 ∧ Q * P = 1 ∧ ∀ i j t,
      (∑ k, a.repr (a i * a j) k * P t k) =
        ∑ u, ∑ v, P u i * (P v j * b.repr (b u * b v) t) := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
      apply congrArg (LinearMap.toMatrix b b)
      ext x
      exact e.apply_symm_apply x
    · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id a]
      apply congrArg (LinearMap.toMatrix a a)
      ext x
      exact e.symm_apply_apply x
    · intro i j t
      simp only [LinearMap.toMatrix_apply]
      apply (entry_iff a b e.toLinearEquiv.toLinearMap i j t).mp
      exact congrArg (fun y => b.repr y t) (map_mul e (a i) (a j))
  · rintro ⟨hp, hq, h⟩
    let l := Matrix.toLinOfInv a b hp hq
    have mat : LinearMap.toMatrix a b l.toLinearMap = P :=
      LinearMap.toMatrix_toLin a b P
    have basis_mul (i j : I) : l (a i * a j) = l (a i) * l (a j) := by
      apply b.repr.injective
      apply Finsupp.ext
      intro t
      apply (entry_iff a b l.toLinearMap i j t).mpr
      have H := h i j t
      rw [← mat] at H
      simp only [LinearMap.toMatrix_apply] at H
      exact H
    have mul (x y : A) : l (x * y) = l x * l y := by
      calc
        _ = l ((∑ i, a.repr x i • a i) * (∑ j, a.repr y j • a j)) := by
          rw [a.sum_repr, a.sum_repr]
        _ = (∑ i, a.repr x i • l (a i)) * (∑ j, a.repr y j • l (a j)) := by
          simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
            mul_smul_comm, map_smul, basis_mul]
        _ = _ := by simp only [← map_smul, ← map_sum, a.sum_repr]
    have one : l 1 = 1 := by
      obtain ⟨x,hx⟩ := l.surjective 1
      have H := mul 1 x
      rw [one_mul, hx, mul_one] at H
      exact H.symm
    refine ⟨AlgEquiv.ofLinearEquiv l one mul, mat, ?_⟩
    exact LinearMap.toMatrix_toLin b a Q

end Q473.Table2267
