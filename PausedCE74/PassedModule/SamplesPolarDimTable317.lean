import Mathlib
import SearchLeaf19Ideal
namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarDimTable317 {M J : Type} [Field M] [Finite J]
    (S : Set (MvPolynomial J M))
    (dim : Ring.KrullDimLE 0 (MvPolynomial J M ⧸ Ideal.span S)) :
    ∃ (n : ℕ) (v : Fin n → MvPolynomial J M) (u : Fin n → M)
      (c : Fin n → J → Fin n → M),
      (1 - ∑ i, u i • v i ∈ Ideal.span S) ∧
      ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S := by
  classical
  letI := Fintype.ofFinite J
  letI : Module.Finite M (MvPolynomial J M ⧸ Ideal.span S) :=
    (Module.finite_iff_krullDimLE_zero M _).mpr dim
  let b := Module.finBasis M (MvPolynomial J M ⧸ Ideal.span S)
  choose v hv using fun i => Ideal.Quotient.mk_surjective (b i)
  let q := Ideal.Quotient.mkₐ M (Ideal.span S)
  have hq : ∀ i, q (v i) = b i := hv
  have red (p : MvPolynomial J M) :
      p - ∑ i, b.repr (q p) i • v i ∈ Ideal.span S := by
    have hz : q (p - ∑ i, b.repr (q p) i • v i) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_smul, hq]
      exact (b.sum_repr (q p)).symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  exact ⟨Module.finrank M (MvPolynomial J M ⧸ Ideal.span S), v,
    fun i => b.repr (q 1) i, fun i j k => b.repr (q (v i * X j)) k,
    red 1, fun i j => red (v i * X j)⟩

#print axioms polarDimTable317
end Q473Plus.Effect.Payload
