import Mathlib

/-! Base extension by algebraic constants in Section 3. -/

open scoped TensorProduct
namespace Q473.CountBridge

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Every coefficient of the minimal polynomial over the larger field is
integral over the smaller field, hence already belongs to it. -/
theorem minpoly_map_of_constants (h : algebraicClosure k K = ⊥)
    {E : Type*} [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    {x : E} (hx : IsIntegral k x) :
    (minpoly k x).map (algebraMap k K) = minpoly K x := by
  apply minpoly.map_algebraMap hx
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro i
  rw [← IntermediateField.mem_bot, ← h, mem_algebraicClosure_iff']
  exact Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx)
    (minpoly.monic hx.tower_top) (minpoly.dvd_map_of_isScalarTower k K x) i

variable [CharZero k]

/-- A primitive element has the same degree after extension, so its powers
remain linearly independent. -/
private theorem finite_constants_disjoint (h : algebraicClosure k K = ⊥)
    {E : Type*} [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (A : IntermediateField k E) [FiniteDimensional k A] : A.LinearDisjoint K := by
  let b := Field.powerBasisOfFiniteOfSeparable k A
  have degree : (minpoly K (A.val b.gen)).natDegree = b.dim := by
    rw [← minpoly_map_of_constants h (b.isIntegral_gen.map A.val),
      Polynomial.natDegree_map, minpoly.algHom_eq A.val A.val.injective, b.natDegree_minpoly]
  apply IntermediateField.LinearDisjoint.of_basis_left b.basis
  have li := linearIndependent_pow (K := K) (A.val b.gen)
  rw [degree] at li
  simpa only [Function.comp_def, b.basis_eq_pow, map_pow] using li

/-- Linear disjointness with an arbitrary algebraic extension follows by
testing the finite subalgebras of its image in an algebraic closure of K. -/
theorem geometric_constants_domain (h : algebraicClosure k K = ⊥)
    (L : Type*) [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    IsDomain (K ⊗[k] L) := by
  let f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let g : L →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  have : Algebra.IsAlgebraic k g.range := (AlgEquiv.ofInjective g g.injective).isAlgebraic
  apply Subalgebra.LinearDisjoint.isDomain_of_injective f.injective g.injective
  apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_right
  intro B _ hB
  let A := Algebra.IsAlgebraic.toIntermediateField B
  have : FiniteDimensional k A := hB
  exact Subalgebra.LinearDisjoint.symm (finite_constants_disjoint h A)

/-- The affine algebra embeds into its function field after scalar extension. -/
theorem affine_geometric_constants_domain (h : algebraicClosure k K = ⊥)
    {R : Type*} [CommRing R] [Algebra k R] (f : R →ₐ[k] K) (hf : Function.Injective f)
    (L : Type*) [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    IsDomain (R ⊗[k] L) := by
  have := geometric_constants_domain h L
  let g := Algebra.TensorProduct.map f (AlgHom.id k L)
  have hg : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  exact hg.isDomain g.toRingHom

end Q473.CountBridge
