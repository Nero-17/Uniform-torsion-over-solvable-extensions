import Q473HilbertBranchStalk

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

noncomputable def hilbert_open_branch_equiv473
    {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (i : A ⟶ B) [IsOpenImmersion i]
    (hit : i (genericPoint A) = genericPoint B) :
    B.functionField ≃+* A.functionField :=
  (eqToIso (congrArg B.presheaf.stalk hit.symm) ≪≫
    asIso (i.stalkMap (genericPoint A))).commRingCatIsoToRingEquiv

theorem hilbert_open_branch_trdeg473
    {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (i : A ⟶ B) [IsOpenImmersion i]
    (hit : i (genericPoint A) = genericPoint B)
    (K : Type) [Field K] [Algebra K B.functionField] (m : ℕ)
    (localDim : letI := ((branchGenericMap i hit).comp
      (algebraMap K B.functionField)).toAlgebra
      Algebra.trdeg K A.functionField = m) :
    Algebra.trdeg K B.functionField = m := by
  letI := ((branchGenericMap i hit).comp (algebraMap K B.functionField)).toAlgebra
  let e : B.functionField ≃ₐ[K] A.functionField :=
    { hilbert_open_branch_equiv473 i hit with commutes' := fun _ => rfl }
  change Algebra.trdeg K A.functionField = m at localDim
  exact (le_antisymm (_root_.trdeg_le_of_injective e.toAlgHom e.injective)
    (_root_.trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)).trans localDim

end Q473Plus.Effect.Payload
