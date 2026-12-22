import Q473Plus.Effect.StdJacobian
import Q473Plus.Effect.StdGradientSpan
import Q473Plus.Effect.StdMinorForward
import Q473Plus.Effect.StdMinorBackward
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {p r t : ℕ}

def gradientBound (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (m : ℕ) : Prop :=
  ∀ z ∈ zeroLocus Ω P, z ≠ 0 → m ≤ finrank Ω (Submodule.span Ω (gradient z '' (P : Set _)))

set_option maxHeartbeats 1600000 in
theorem stdJacobian_rank (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (m d : ℕ) (x : Fin p → Ω) :
    let P := coneIdeal c g x
    P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω) →
    (∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d) →
    Ideal.span (Set.range fun i => (g i).poly (familyCoeff c x)) = degreeSpan P d →
    (holds c (stdJacobian one g m) x ↔ gradientBound P m) := by
  intro P hom trunc gen
  rw [stdJacobian_spec c one hc]
  let F := fun i => (g i).poly (familyCoeff c x)
  have localRank (z : Fin 1 × Fin r → Ω) (hz : z ∈ zeroLocus Ω P) (ne : z ≠ 0) :
      (∃ (rows : Fin m → Fin t) (cols : Fin m → Fin r),
        (Matrix.of fun i j => aeval z (pderiv (0,cols j) (F (rows i)))).det ≠ 0) ↔
      m ≤ finrank Ω (Submodule.span Ω (gradient z '' (P : Set _))) := by
    rw [← chart_gradient_span P d hom trunc (Set.range F) gen z hz ne,← Set.range_comp]
    constructor
    · rintro ⟨rows,cols,h⟩
      exact minor_rank_le (gradient z ∘ F) rows cols h
    · exact rank_le_minor (gradient z ∘ F)
  constructor
  · intro h z hz ne
    apply (localRank z hz ne).mp
    let u := fun i => z (0,i)
    have e : (fun j : Fin 1 × Fin r => u j.2) = z := by
      funext j
      exact congrArg z (Prod.ext (Subsingleton.elim _ _) rfl)
    have hu : u ≠ 0 := fun eq => ne (e.symm.trans (by rw [eq]; rfl))
    have hu' := h u ((show u ≠ 0 from hu))
    rw [coneQuery_spec,e] at hu'
    exact hu' hz
  · intro h u ne hu
    rw [coneQuery_spec] at hu
    have hn : (fun j : Fin 1 × Fin r => u j.2) ≠ 0 :=
      fun e => ne (funext fun i => congrFun e (0,i))
    exact (localRank _ hu hn).mpr (h _ hu hn)
end Q473Plus.Effect.Atlas.Query

