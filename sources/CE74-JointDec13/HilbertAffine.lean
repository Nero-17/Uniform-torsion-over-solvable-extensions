import Mathlib.AlgebraicGeometry.Morphisms.Separated

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {U V X : Scheme.{0}} [IsAffine U] [IsAffine V]
    (f : U ⟶ X) (g : V ⟶ X)

theorem hilbertAffinePullback [X.IsSeparated] : IsAffine (pullback f g) := by
  letI : IsAffineHom f := IsAffineHom.of_comp f (terminal.from X)
  exact isAffine_of_isAffineHom (pullback.snd f g)

theorem hilbertAffineChart [X.IsSeparated] [IsOpenImmersion f] [IsOpenImmersion g] :
    ∃ i : Spec Γ(pullback f g, ⊤) ≅ pullback f g,
      IsOpenImmersion (i.hom ≫ pullback.fst f g ≫ f) ∧
      i.hom ≫ pullback.fst f g ≫ f = i.hom ≫ pullback.snd f g ≫ g := by
  letI := hilbertAffinePullback f g
  refine ⟨(pullback f g).isoSpec.symm, inferInstance, ?_⟩
  rw [pullback.condition]

end Q473Plus.Effect.FiniteProof.Project19
