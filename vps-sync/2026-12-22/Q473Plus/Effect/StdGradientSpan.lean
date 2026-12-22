import Q473Plus.Effect.StdGradient
import Q473Plus.Effect.StdGradientPower

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem chart_gradient_span (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (trunc : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d)
    (S : Set (MvPolynomial (Fin 1 × Fin r) Ω)) (gen : Ideal.span S = degreeSpan P d)
    (z : Fin 1 × Fin r → Ω) (hz : z ∈ zeroLocus Ω P) (ne : z ≠ 0) :
    Submodule.span Ω (gradient z '' S) = Submodule.span Ω (gradient z '' (P : Set _)) := by
  have sub : Ideal.span S ≤ P := by
    rw [gen]
    apply Ideal.span_le.mpr
    exact fun f hf => hf.1
  refine le_antisymm (Submodule.span_mono (Set.image_mono
    (show S ⊆ (P : Set _) from fun f hf => sub (Ideal.subset_span hf)))) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨g,hg,he⟩ := chart_gradient_power P d hom trunc z hz ne f hf
  have hz' : z ∈ zeroLocus Ω (Ideal.span S) :=
    mem_zeroLocus_iff.mpr fun p hp => mem_zeroLocus_iff.mp hz p (sub hp)
  rw [show gradient z f = gradient z g from funext he]
  exact gradient_mem_span z S hz' g (gen.symm ▸ hg)
end Q473Plus.Effect.Atlas.Query

