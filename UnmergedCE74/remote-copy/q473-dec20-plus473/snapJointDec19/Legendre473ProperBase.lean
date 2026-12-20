import Legendre473ProperProjectiveFull

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
namespace Q473Plus.Effect.RankTables
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => homogeneousSubmodule (Fin 2) ℚ

def legendre473_line_base : Proj G ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero G ≫ Spec.map (legendre473_degree_zero_equiv ℚ).toCommRingCatIso.hom

instance : IsProper legendre473_line_base :=
  legendre473_projective_line_to_base ℚ

theorem legendre473_affine_chart_base
    (f : MvPolynomial (Fin 2) ℚ) (hf : f ∈ G 1)
    (e : Away G f ≃+* Polynomial ℚ) :
    (Spec.map e.toCommRingCatIso.hom ≫ Proj.awayι G f hf (by decide)) ≫
      legendre473_line_base =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) := by
  rw [legendre473_line_base, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

end
end Q473Plus.Effect.RankTables
