import Q473Plus.Effect.GeometryFactors
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K))

def baseRing (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

@[instance_reducible] def baseField : Algebra K X.functionField :=
  ((X.germToFunctionField ⊤).hom.comp (baseRing π ⊤)).toAlgebra

variable (V : X.Opens) [Nonempty V]

theorem base_germ (a : K) :
    X.germToFunctionField V (baseRing π V a) =
      X.germToFunctionField ⊤ (baseRing π ⊤ a) := by
  unfold baseRing Scheme.germToFunctionField
  simp only [CommRingCat.hom_comp,RingHom.comp_apply]
  conv_lhs => rw [← ConcreteCategory.comp_apply]; erw [X.presheaf.germ_res]
  conv_rhs => rw [← ConcreteCategory.comp_apply]; erw [X.presheaf.germ_res]

def chartEmbedding :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    Γ(X,V) →ₐ[K] X.functionField :=
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  { (X.germToFunctionField V).hom with commutes' := base_germ π V }

def imageRing :
    letI := baseField π
    Subalgebra K X.functionField :=
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  (chartEmbedding π V).range

def imageEquiv :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    Γ(X,V) ≃ₐ[K] imageRing π V :=
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  AlgEquiv.ofInjective (chartEmbedding π V) (X.germToFunctionField_injective V)
end
end Q473Plus.Effect.Payload
