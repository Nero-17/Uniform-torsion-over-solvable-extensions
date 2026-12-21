import Q473HilbertChartDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload
theorem hilbert_open_restriction_invariant473
    {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (i : A ⟶ B) [IsOpenImmersion i]
    (hit : i (genericPoint A) = genericPoint B)
    (K : Type) [Field K] [Algebra K B.functionField]
    (m n : ℕ) (dm : topologicalKrullDim A = m)
    (tm : letI := ((branchGenericMap i hit).comp (algebraMap K B.functionField)).toAlgebra
          Algebra.trdeg K A.functionField = m)
    (dn : topologicalKrullDim B = n) (tn : Algebra.trdeg K B.functionField = n) :
    topologicalKrullDim A = topologicalKrullDim B := by
  have e : m = n := by
    have e' := (hilbert_open_branch_trdeg473 i hit K m tm).symm.trans tn
    exact_mod_cast e'
  rw [dm,dn,e]
end Q473Plus.Effect.Payload
