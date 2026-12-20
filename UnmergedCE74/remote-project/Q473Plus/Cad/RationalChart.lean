import Q473Plus.Cad.RationalDensity
open Set TensorProduct
namespace Q473Plus.Cad
variable {K k X : Type} [Field K] [Field k] [Algebra K k] [TopologicalSpace X] [IrreducibleSpace X]
    (R : Subalgebra K (X → K))
def coordinateValue (x : X) : R →ₐ[K] K where
  toFun r := r.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
omit [TopologicalSpace X] [IrreducibleSpace X] in
theorem coordinate_separates (r : R) (h : ∀ x, coordinateValue R x r = 0) : r = 0 :=
  Subtype.ext (funext h)
theorem coordinate_domain (op : ∀ r : R, IsOpen {x | r.val x ≠ 0}) : IsDomain R := by
  let : NoZeroDivisors R := by
    constructor
    intro a b h
    by_contra! hn
    have ne (r : R) (hr : r ≠ 0) : {x | r.val x ≠ 0}.Nonempty := by
      by_contra n
      apply hr
      apply coordinate_separates R
      intro x
      by_contra neq
      exact n ⟨x,neq⟩
    obtain ⟨x,hx,hy⟩ := nonempty_preirreducible_inter (op a) (op b) (ne a hn.1) (ne b hn.2)
    exact mul_ne_zero hx hy (congrArg (coordinateValue R x) h)
  exact NoZeroDivisors.to_isDomain _
theorem rational_chart (op : ∀ r : R, IsOpen {x | r.val x ≠ 0}) :
    IsDomain (k ⊗[K] R) ∧
    ∀ z : k ⊗[K] R, z ≠ 0 → ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, scalarEvaluation (coordinateValue R x) z ≠ 0 := by
  let := coordinate_domain R op
  refine ⟨geometrically_integral_of_rational_density (coordinateValue R) (coordinate_separates R),?_⟩
  intro z hz
  obtain ⟨r,hr,nonzero⟩ := rational_nonvanishing (coordinateValue R)
    (fun x => scalarEvaluation (coordinateValue R x)) (fun x => scalarEvaluation_tmul _) z hz
  refine ⟨_,op r,?_,nonzero⟩
  by_contra h
  apply hr
  apply coordinate_separates R
  intro x
  by_contra neq
  exact h ⟨x,neq⟩
end Q473Plus.Cad
