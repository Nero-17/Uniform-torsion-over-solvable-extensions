import Q473Plus.Effect.PatchRelations
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial TensorProduct
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}

theorem chart_extension_iso (Ω : Type) [Field Ω] [Algebra K Ω]
    (x : Fin n → S) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E) :
    ∃ e : Ω ⊗[K] S ≃ₐ[Ω] (MvPolynomial (Fin n) Ω ⧸ Ideal.span
      (Set.range fun j : Fin E.length => (E.get j).poly (algebraMap K Ω))),
      ∀ i, e ((1 : Ω) ⊗ₜ[K] x i) = Ideal.Quotient.mk _ (X i) := by
  let R := MvPolynomial (Fin n) K
  let I := RingHom.ker (aeval (R := K) x).toRingHom
  let f := Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := R)
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) K Ω
  have eq (u : Formula K (Fin n)) : e (f (u.poly id)) = u.poly (algebraMap K Ω) := by
    change MvPolynomial.algebraTensorAlgEquiv K Ω ((1 : Ω) ⊗ₜ[K] u.poly id) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    induction u <;> simp_all only [Formula.poly, id_eq, map_C, map_X, map_add, map_sub, map_mul]
  have he : (I.map f).map e.toRingEquiv = Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω)) := by
    unfold I
    rw [rel, Ideal.map_span, Ideal.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j,(eq _).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨_,⟨E.get j,List.get_mem E j,rfl⟩,rfl⟩,eq _⟩
  have onto : Function.Surjective (aeval (R := K) x) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro y
    change y ∈ (aeval (R := K) x).range
    rw [full]
    trivial
  let a := Ideal.quotientKerAlgEquivOfSurjective onto
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) a.symm
  let c := Algebra.TensorProduct.tensorQuotientEquiv (R := K) Ω R Ω I
  let d := Ideal.quotientEquivAlg (I.map f) _ e he.symm
  refine ⟨(b.trans c).trans d, fun i => ?_⟩
  have ai : a.symm (x i) = Ideal.Quotient.mk I (X i) := by
    apply a.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (aeval_X x i).symm
  change d (c ((1 : Ω) ⊗ₜ[K] a.symm (x i))) = _
  rw [ai]
  change Ideal.Quotient.mk _ (MvPolynomial.algebraTensorAlgEquiv K Ω
    ((1 : Ω) ⊗ₜ[K] (X i : R))) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, map_X]

end Q473Plus.Effect.Payload
