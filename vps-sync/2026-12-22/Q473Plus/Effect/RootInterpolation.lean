import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree

variable {L : Type} [Field L] {e : ℕ}

theorem interpolate (roots : Fin e → L) (hr : Function.Injective roots) (v : Fin e → L) :
    ∃ p : Polynomial L, p.degree < e ∧ ∀ i, p.eval (roots i) = v i := by
  have hinj : Set.InjOn roots (↑(Finset.univ : Finset (Fin e)) : Set (Fin e)) := hr.injOn
  refine ⟨Lagrange.interpolate Finset.univ roots v, ?_, fun i => ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt v hinj
  · exact Lagrange.eval_interpolate_at_node v hinj (Finset.mem_univ i)

end Q473Plus.Effect.Degree

