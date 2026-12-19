import Q473Plus.Effect.ProjectiveDenSearch
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {m : ℕ}
  (x : J → Fin m → S) (A : J → Subalgebra K S) (h t : J → Sˣ) (i : J)
  (out : ℕ × (J → Formula K (Fin m)))

def readsDenominator : Prop :=
  ∃ f : Sˣ, denominatorSpec A h t i f out.1 ∧
    ∀ q, chartExpression (x q) (out.2 q) = (f:S) * (h q:S)^out.1

def recoverDenominator (valid : readsDenominator x A h t i out) :
    {f : Sˣ // denominatorSpec A h t i f out.1} := by
  let u := chartExpression (x i) (out.2 i) / (h i:S)^out.1
  have correct : ∀ f : Sˣ, (∀ q, chartExpression (x q) (out.2 q) = (f:S) * (h q:S)^out.1) →
      u = (f:S) := by
    intro f hf
    unfold u
    rw [hf i,mul_div_cancel_right₀ _ (pow_ne_zero _ (h i).ne_zero)]
  have nz : u ≠ 0 := by
    obtain ⟨f,_,hf⟩ := valid
    rw [correct f hf]
    exact f.ne_zero
  refine ⟨Units.mk0 u nz,?_⟩
  obtain ⟨f,spec,hf⟩ := valid
  rw [show Units.mk0 u nz = f from Units.ext (correct f hf)]
  exact spec

end Q473Plus.Effect.Payload
