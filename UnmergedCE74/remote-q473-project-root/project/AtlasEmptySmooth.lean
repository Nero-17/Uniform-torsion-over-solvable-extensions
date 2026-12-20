import Q473Plus.Effect.GeometricLive
import Q473Plus.Effect.SmoothChartGate

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload MvPolynomial

theorem emptySmooth {b : ℕ} (E : List (Formula ℂ (Fin b)))
    (h : ¬ ∃ x : Fin b → ℂ, ∀ p ∈ E, chartExpression x p = 0) :
    Algebra.Smooth ℂ (MvPolynomial (Fin b) ℂ ⧸ equationIdeal E) := by
  have ht : equationIdeal E = ⊤ := by
    by_contra hn
    obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨f,hf⟩ := affine_point (K := ℂ) ℂ J
    have e : aeval (R := ℂ) (fun i => f (X i)) = f := by ext i; simp
    apply h
    refine ⟨fun i => f (X i),fun u hu => ?_⟩
    rw [← expression_aeval,e]
    apply RingHom.mem_ker.mp
    change u.poly id ∈ RingHom.ker f.toRingHom
    rw [hf]
    exact le (Ideal.subset_span ⟨u,hu,rfl⟩)
  refine (smooth_generators E).mpr ⟨fun i => .var i, ?_, ?_⟩
  · intro q _
    rw [equationIdeal_squareEquations, ht, pow_two, Ideal.top_mul]
    exact Submodule.mem_top
  · intro i
    rw [ht]
    exact Submodule.mem_top

#print axioms emptySmooth
end Q473Plus.Effect.Atlas.Query
