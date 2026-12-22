import Q473Plus.Effect.PrimeDescent
import Q473Plus.Effect.ZeroLocusProduct

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
open scoped TensorProduct

theorem geometric_membership {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {n : ℕ} (E : List (Formula K (Fin n)))
    (h : (Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω))).IsRadical) (p : Formula K (Fin n)) :
    p.poly id ∈ equationIdeal E ↔ ∀ x : Fin n → Ω,
      (∀ j, MvPolynomial.eval x ((E.get j).poly (algebraMap K Ω)) = 0) →
        MvPolynomial.eval x (p.poly (algebraMap K Ω)) = 0 := by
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
  rw [← Degree.zeroLocusProduct_mem _ h, ← he, ← eq p, ← Ideal.mem_comap,
    Ideal.comap_map_of_bijective (f := e) e.bijective, ← Ideal.mem_comap]
  unfold f R
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat]

end Q473Plus.Effect.Payload

