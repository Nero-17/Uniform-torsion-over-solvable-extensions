import Q473Plus.Effect.NonemptyTest
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
open scoped TensorProduct

theorem prime_descent {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (E : List (Formula K (Fin n)))
    (h : (Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω))).IsPrime) :
    IsDomain (MvPolynomial (Fin n) K ⧸ equationIdeal E) := by
  let R := MvPolynomial (Fin n) K
  let f := algebraMap R (R ⊗[K] Ω)
  let e := (Algebra.TensorProduct.comm K R Ω).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) K Ω).toRingEquiv
  have eq (u : Formula K (Fin n)) : e (f (u.poly id)) = u.poly (algebraMap K Ω) := by
    change MvPolynomial.algebraTensorAlgEquiv K Ω ((1 : Ω) ⊗ₜ[K] u.poly id) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    induction u <;> simp_all only [Formula.poly, id_eq, map_C, map_X, map_add, map_sub, map_mul]
  have he : ((equationIdeal E).map f).map e = Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω)) := by
    rw [equationIdeal, Ideal.map_span, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j,(eq _).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨_,⟨E.get j,List.get_mem E j,rfl⟩,rfl⟩,eq _⟩
  have hp : (((equationIdeal E).map f).map e).IsPrime := he.symm ▸ h
  have hm := Ideal.IsPrime.comap e (K := ((equationIdeal E).map f).map e)
  rw [Ideal.comap_map_of_bijective (f := e) e.bijective] at hm
  have hc := Ideal.IsPrime.comap f (K := (equationIdeal E).map f)
  unfold f R at hc
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hc
  infer_instance

end Q473Plus.Effect.Payload
