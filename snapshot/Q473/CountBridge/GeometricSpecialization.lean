import Q473.CountBridge.GeometricConstants
import Q473.CountBridge.Specialize

/-! From algebraic to arbitrary extensions of the ground field. -/

open scoped TensorProduct
namespace Q473.CountBridge

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A nonzero tensor has a nonzero coefficient in a basis of the left field. -/
private theorem nonzero_coefficient {A : Type*} [CommRing A] [Algebra k A]
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k K) (x : K ⊗[k] A) (hx : x ≠ 0) :
    ∃ i, TensorProduct.equivFinsuppOfBasisLeft b x i ≠ 0 := by
  by_contra! h
  apply hx
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i
  exact h i

/-- Specialize a finite type domain at one closed point where a nonzero
coefficient of each factor survives. Their product stays nonzero there. -/
private theorem tensor_nonzero_of_finite_type [CharZero k] (h : algebraicClosure k K = ⊥)
    {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {x y : K ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k K
  obtain ⟨i, hi⟩ := nonzero_coefficient b x hx
  obtain ⟨j, hj⟩ := nonzero_coefficient b y hy
  obtain ⟨L, _, _, finite, φ, hφ⟩ := exists_finite_specialization k _ (mul_ne_zero hi hj)
  let _ : FiniteDimensional k L := finite
  have := geometric_constants_domain h L
  let g := Algebra.TensorProduct.map (AlgHom.id K K) φ
  have coeff (z : K ⊗[k] A) (a : _) :
      φ (TensorProduct.equivFinsuppOfBasisLeft b z a) =
        TensorProduct.equivFinsuppOfBasisLeft b (g z) a := by
    induction z with
    | tmul u v => simp [g]
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
  intro hz
  have zero : g x * g y = 0 := by rw [← map_mul, hz, map_zero]
  apply hφ
  rw [map_mul, coeff, coeff]
  rcases mul_eq_zero.mp zero with eq | eq
  · rw [eq, map_zero, Finsupp.zero_apply, zero_mul]
  · rw [eq, map_zero, Finsupp.zero_apply, mul_zero]

/-- Put two tensors in a single finitely generated subalgebra of the
right factor, so that the relation between them can be descended. -/
private theorem finite_tensor_pair {L : Type*} [Field L] [Algebra k L]
    (x y : K ⊗[k] L) :
    ∃ C : Subalgebra k L, C.FG ∧ x ∈ C.baseChange K ∧ y ∈ C.baseChange K := by
  classical
  obtain ⟨S, hs⟩ := TensorProduct.exists_finset x
  obtain ⟨T, ht⟩ := TensorProduct.exists_finset y
  refine ⟨Algebra.adjoin k ((S ∪ T).image Prod.snd : Set L),
    Subalgebra.fg_adjoin_finset _, ?_, ?_⟩
  · rw [hs]
    exact Subalgebra.sum_mem _ fun s h => Subalgebra.tmul_mem_baseChange
      (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_union_left T h))) s.1
  · rw [ht]
    exact Subalgebra.sum_mem _ fun t h => Subalgebra.tmul_mem_baseChange
      (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_union_right S h))) t.1

/-- Scalar extension by any field preserves integrality of the function
field when the ground field is relatively algebraically closed in it. -/
theorem geometric_tensor_domain [CharZero k] (h : algebraicClosure k K = ⊥)
    (L : Type*) [Field L] [Algebra k L] : IsDomain (K ⊗[k] L) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y hxy
  obtain ⟨C, fg, hx, hy⟩ := finite_tensor_pair x y
  have : Algebra.FiniteType k C := C.fg_iff_finiteType.mp fg
  let g := Algebra.TensorProduct.map (AlgHom.id K K) C.val
  have inj : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap C.val.toLinearMap Subtype.val_injective
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  change g u = x at hu
  change g v = y at hv
  have zero : u * v = 0 := inj (by rw [map_mul, hu, hv, hxy, map_zero])
  by_contra! ne
  exact tensor_nonzero_of_finite_type h
    (show u ≠ 0 from fun e => ne.1 (hu.symm.trans (by rw [e, map_zero])))
    (show v ≠ 0 from fun e => ne.2 (hv.symm.trans (by rw [e, map_zero]))) zero

end Q473.CountBridge
