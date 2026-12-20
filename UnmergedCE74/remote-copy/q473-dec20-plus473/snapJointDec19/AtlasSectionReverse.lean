import AtlasSectionMatching
import AtlasSectionNonzero
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Q473Plus.Effect.Payload
variable {k S J T : Type} [Field k] [Field S] [Algebra k S] [Field T]
    (A : J → Subalgebra k S) (h t : J → Sˣ)

theorem tuple_reverse_local (d : ℤ × ℤ) (ι : S →+* T) (i : J)
    (s : S) (a : ∀ j, A j) (hs : (s,a) ∈ tupleSpace A h t d)
    (hn : (s,a) ≠ 0) :
    (A i).val (a i) ≠ 0 ∧
      ∀ j, ι ((a j : S) * chartFactor h t d i) =
        ι ((a i : S) * chartFactor h t d j) := by
  have ha : ∀ j, (a j : S) = s * chartFactor h t d j :=
    (tupleSpace_iff_mapped_matching A h t (RingHom.id S) d (s,a)).1 hs
  have hne : s ≠ 0 := by
    intro hz
    apply hn
    refine Prod.ext hz ?_
    change a = 0
    funext j
    apply Subtype.ext
    change (a j : S) = 0
    rw [ha, hz, zero_mul]
  constructor
  · change (a i : S) ≠ 0
    rw [ha]
    exact mul_ne_zero hne (h i ^ d.1 * t i ^ d.2 : Sˣ).ne_zero
  · intro j
    rw [ha j, ha i, mul_right_comm s]

#print axioms tuple_reverse_local

open scoped QuotientGroup
theorem section_geometric_value (K Ω R : Type) [Field K] [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (x : R) (hx : x ≠ 0) : ∃ v : R →ₐ[K] Ω, v x ≠ 0 := by
  haveI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  by_contra! h
  apply hx
  change x ∈ (⊥ : Ideal R)
  have he := isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing R)
    ⊥ (inferInstance : (⊥ : Ideal R).IsPrime)
  rw [← he]
  apply Ideal.mem_sInf.mpr
  intro M hM
  haveI : M.IsMaximal := hM.2
  letI := Ideal.Quotient.field M
  haveI := finite_of_finite_type_of_isJacobsonRing K (R ⧸ M)
  let u : (R ⧸ M) →ₐ[K] Ω := IsAlgClosed.lift
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply u.injective
  rw [map_zero]
  exact h (u.comp (Ideal.Quotient.mkₐ K M))

#print axioms section_geometric_value
end Q473Plus.Effect.Payload
