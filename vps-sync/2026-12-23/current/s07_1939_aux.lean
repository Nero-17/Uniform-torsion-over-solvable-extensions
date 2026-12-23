import Mathlib

namespace Q473.Geometric1939

open Module

variable {L A B V I J : Type*} [Field L] [Ring A] [Ring B]
  [Algebra L A] [Algebra L B] [Fintype I] [Fintype J]

/-- A product in the source basis, transported and expanded in the target
basis. No invertibility of the inclusion of the two algebras is required. -/
theorem product_entry (a : Basis I L A) (b : Basis J L B)
    (ι : A →ₐ[L] B) (i j : I) (t : J) :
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
  exact (source (a i * a j)).symm.trans
    ((congrArg c (map_mul ι (a i) (a j))).trans (target _ _))

variable [AddCommGroup V] [Module L V]

/-- A column over the extension field acts by the same operator in the
geometric algebra. The trace-swap exclusion applies to this very element. -/
theorem column_contradiction
    (ι : A →ₐ[L] B) (ρ : A →ₐ[L] Module.End L V)
    (σ : B →ₐ[L] Module.End L V)
    (β : I → L) (f : I → A)
    (compat : ∀ i, σ (ι (f i)) = ρ (f i))
    (one : Module.finrank L (LinearMap.range (∑ i, β i • ρ (f i))) = 1)
    (exclude : ∀ z : B, Module.finrank L (LinearMap.range (σ z)) ≠ 1) :
    False := by
  apply exclude (ι (∑ i, β i • f i))
  have hop : σ (ι (∑ i, β i • f i)) = ∑ i, β i • ρ (f i) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, compat]
  exact (congrArg (fun T : Module.End L V => Module.finrank L (LinearMap.range T)) hop).trans one

end Q473.Geometric1939
