import SearchParams
import CommonChartBase
import Q473Plus.Effect.DenseGI
import Q473Plus.Effect.GeometricDomain
import Q473Plus.Effect.EquationAtlasComplete

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query TensorProduct
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem equationGI {L Ω : Type} [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] {b : ℕ}
    (H : Fin b → List (Formula L (Fin b))) (α : L) (field : Coeff)
    (rep : Payload.Represents field α) (ref : SimmonsTowsner Ω) (ticket : ℕ)
    (pass : equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true) :
    GeometricallyIrreducible (equationBase H) := by
  classical
  let solve := fieldDecision decideAtlas α field rep
  have correct := fieldDecision_correct (Ω := Ω) decideAtlas α field rep decideAtlas_correct
  obtain ⟨integ,sm,prop,closed,rels⟩ := equation_atlas_checked solve ref correct H ticket pass
  obtain ⟨⟨⟨i,hi⟩,good⟩,_,_⟩ := (equation_atlas_check_iff solve ref correct H).mp ⟨ticket,pass⟩
  let t := equationBase H
  let g := equationCoordinates H
  have ne : Nonempty (g ⁻¹ᵁ coordOpen i) :=
    (liveIndices_spec t g (Equiv.refl _) H rels i).mp hi
  let U := g ⁻¹ᵁ coordOpen i
  letI := (baseRing t U).toAlgebra
  have au : IsAffineOpen U := projective_affine g t ⟨i,ne⟩
  let x : Fin b → Γ(equationTarget H,U) := fun l => g.app _ (coordRatio l i)
  have span : Algebra.adjoin L (Set.range x) = ⊤ := all_chart_generates t g (Equiv.refl _) i
  obtain ⟨a,_⟩ := chart_extension_iso Ω x span (H i) (rels i)
  haveI : IsDomain (MvPolynomial (Fin b) Ω ⧸ Ideal.span (Set.range fun j : Fin (H i).length => ((H i).get j).poly (algebraMap L Ω))) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (good i hi).2
  haveI : IsDomain (Ω ⊗[L] Γ(equationTarget H,U)) := a.injective.isDomain _
  haveI : IsDomain (Γ(equationTarget H,U) ⊗[L] Ω) :=
    (Algebra.TensorProduct.comm L Γ(equationTarget H,U) Ω).injective.isDomain _
  haveI : IsDominant au.fromSpec := by
    rw [isDominant_iff,DenseRange,au.range_fromSpec]
    exact U.isOpen.dense ⟨ne.some.val,ne.some.property⟩
  haveI : GeometricallyIntegral (au.fromSpec ≫ t) := by
    rw [chartBaseMap t au]
    exact Q473Plus.Dominance.geometric_integral_of_domain (Ω := Ω)
  haveI : IsProper t := prop
  haveI : QuasiCompact (au.fromSpec ≫ t) := by
    rw [chartBaseMap t au]
    infer_instance
  haveI : QuasiCompact au.fromSpec := QuasiCompact.of_comp au.fromSpec t
  haveI : GeometricallyIntegral t := Q473Plus.Dominance.geometricallyIntegral_of_dense au.fromSpec t
  exact inferInstanceAs (GeometricallyIrreducible t)

#print axioms equationGI
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

