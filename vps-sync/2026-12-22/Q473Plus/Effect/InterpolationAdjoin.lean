import Mathlib

namespace Q473Plus.Effect.Degree
open Polynomial

variable {k K J : Type} [Field k] [Field K] [Algebra k K] {e : ℕ}

theorem interpolation_adjoin (r : Fin e → k) (hr : Function.Injective r)
    (p : J → Polynomial K) (hp : ∀ j, (p j).degree < e) :
    IntermediateField.adjoin k (Set.range fun a : J × Fin e => (p a.1).coeff a.2.val) =
    IntermediateField.adjoin k (Set.range fun a : Fin e × J =>
      (p a.2).eval (algebraMap k K (r a.1))) := by
  let E := IntermediateField.adjoin k (Set.range fun a : Fin e × J =>
    (p a.2).eval (algebraMap k K (r a.1)))
  let B := IntermediateField.adjoin k (Set.range fun a : J × Fin e => (p a.1).coeff a.2.val)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨j,m⟩,rfl⟩
    change (p j).coeff m.val ∈ E
    let x := fun i => algebraMap k E (r i)
    let y : Fin e → E := fun i => ⟨(p j).eval (algebraMap k K (r i)),
      IntermediateField.subset_adjoin k _ ⟨(i,j),rfl⟩⟩
    have hx : Set.InjOn x ↑(Finset.univ : Finset (Fin e)) :=
      ((algebraMap k E).injective.comp hr).injOn
    let q := Lagrange.interpolate Finset.univ x y
    have eq : p j = q.map (algebraMap E K) := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin e))
        (((algebraMap k K).injective.comp hr).injOn)
      · simpa using hp j
      · exact lt_of_le_of_lt degree_map_le (Lagrange.degree_interpolate_lt y hx)
      · intro i hi
        change (y i : K) = (q.map (algebraMap E K)).eval (algebraMap E K (x i))
        rw [eval_map, eval₂_at_apply]
        exact congrArg (algebraMap E K) (Lagrange.eval_interpolate_at_node y hx hi).symm
    rw [eq, coeff_map]
    exact (q.coeff m.val).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change (p j).eval (algebraMap k K (r i)) ∈ B
    rw [eval_eq_sum, Polynomial.sum]
    apply B.sum_mem
    intro m hm
    have hme : m < e := by
      by_contra! h
      have h' : (e : WithBot ℕ) ≤ (m : WithBot ℕ) := by exact_mod_cast h
      exact (mem_support_iff.mp hm) (coeff_eq_zero_of_degree_lt ((hp j).trans_le h'))
    exact B.mul_mem (IntermediateField.subset_adjoin k _ ⟨(j,⟨m,hme⟩),rfl⟩)
      (pow_mem (B.algebraMap_mem (r i)) m)

end Q473Plus.Effect.Degree

