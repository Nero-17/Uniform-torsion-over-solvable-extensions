import AtlasStrat23Tensor
import AtlasStrat23Special
import AtlasStrat23Compat

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial Leaf19
open scoped TensorProduct
set_option maxHeartbeats 1300000
variable {K B T L : Type} [Field K] [Field L] [Algebra K L]

def ontoFibre {A S Ω σ : Type} [CommRing A] [CommRing S] [Field Ω]
    (u : A →+* S) (v : A →+* Ω) (I : Ideal (MvPolynomial σ Ω)) : Prop :=
  letI : Algebra A S := u.toAlgebra
  letI : Algebra A Ω := v.toAlgebra
  ∃ q : (Ω ⊗[A] S) →+* (MvPolynomial σ Ω ⧸ I), Function.Surjective q

theorem ontoFibre_of_vars {A S Ω σ : Type} [CommRing A] [CommRing S] [Field Ω]
    (u : A →+* S) (v : A →+* Ω) (I : Ideal (MvPolynomial σ Ω))
    (φ : S →+* (MvPolynomial σ Ω ⧸ I))
    (compat : ∀ a, φ (u a) = algebraMap Ω (MvPolynomial σ Ω ⧸ I) (v a))
    (vars : ∀ i : σ, ∃ b, φ b = Ideal.Quotient.mk I (X i)) : ontoFibre u v I := by
  letI : Algebra A S := u.toAlgebra
  letI : Algebra A Ω := v.toAlgebra
  exact fibreTensorSurjection (A := A) I φ compat vars

theorem chart_model_map (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (y : B → L) :
    ontoFibre (chartBaseMap E g).toRingHom (aeval y : MvPolynomial B K →ₐ[K] L).toRingHom
      (Ideal.span (fibre_equations E g y)) := by
  refine ontoFibre_of_vars _ _ _ (chartSpecial E g y).toRingHom ?_ ?_
  · exact chart_base_compat E g y (chartSpecial E g y) (chartSpecial_base E g y)
  · rintro (_|t)
    · exact ⟨_,chartSpecial_none E g y⟩
    · exact ⟨_,chartSpecial_fibre E g y t⟩

#print axioms chart_model_map
end Q473Plus.Effect.FiniteProof.Strat22
