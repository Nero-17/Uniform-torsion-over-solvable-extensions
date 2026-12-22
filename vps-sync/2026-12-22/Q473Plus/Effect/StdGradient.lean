import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {J Ω : Type} [Field Ω]

noncomputable def gradient (z : J → Ω) (f : MvPolynomial J Ω) : J → Ω :=
  fun j => aeval z (pderiv j f)

theorem gradient_mem_span (z : J → Ω) (S : Set (MvPolynomial J Ω))
    (hz : z ∈ zeroLocus Ω (Ideal.span S))
    (f : MvPolynomial J Ω) (hf : f ∈ Ideal.span S) :
    gradient z f ∈ Submodule.span Ω (gradient z '' S) := by
  change f ∈ Submodule.span (MvPolynomial J Ω) S at hf
  induction hf using Submodule.span_induction
  · rename_i a ha
    exact Submodule.subset_span ⟨a,ha,rfl⟩
  · have h : gradient z 0 = 0 := by ext j; simp [gradient]
    rw [h]
    exact Submodule.zero_mem _
  · rename_i a b ha hb ia ib
    have h : gradient z (a + b) = gradient z a + gradient z b := by
      ext j
      simp [gradient]
    rw [h]
    exact Submodule.add_mem _ ia ib
  · rename_i a b hb ib
    rw [smul_eq_mul]
    have h : gradient z (a * b) = aeval z a • gradient z b := by
      ext j
      simp only [gradient,Derivation.leibniz,Pi.smul_apply,smul_eq_mul,map_add,map_mul,mem_zeroLocus_iff.mp hz b hb,zero_mul,add_zero]
    rw [h]
    exact Submodule.smul_mem _ _ ib

end Q473Plus.Effect.Atlas.Query


