import AtlasEquationGI
import AtlasComplexExtend
namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry TensorProduct
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem complexIntegralGI {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π] :
    GeometricallyIrreducible π := by
  obtain ⟨_,⟨U,au,rfl⟩,hu,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show genericPoint X ∈ (Set.univ : Set X) from trivial) isOpen_univ
  haveI : Nonempty U := ⟨⟨genericPoint X,hu⟩⟩
  letI := (baseRing π U).toAlgebra
  haveI : IsDomain (Γ(X,U) ⊗[ℂ] ℂ) :=
    (Algebra.TensorProduct.rid ℂ ℂ Γ(X,U)).injective.isDomain _
  haveI : IsDominant au.fromSpec := by
    rw [isDominant_iff,DenseRange,au.range_fromSpec]
    exact U.isOpen.dense ⟨_,hu⟩
  haveI : GeometricallyIntegral (au.fromSpec ≫ π) := by
    rw [chartBaseMap π au]
    exact Q473Plus.Dominance.geometric_integral_of_domain (Ω := ℂ)
  haveI : QuasiCompact (au.fromSpec ≫ π) := by
    rw [chartBaseMap π au]
    infer_instance
  haveI : QuasiCompact au.fromSpec := QuasiCompact.of_comp au.fromSpec π
  haveI : GeometricallyIntegral π := Q473Plus.Dominance.geometricallyIntegral_of_dense au.fromSpec π
  infer_instance
#print axioms complexIntegralGI
end Q473Plus.Effect.Atlas.Query
