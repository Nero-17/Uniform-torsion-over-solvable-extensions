import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree

open Polynomial

variable {L : Type} [Field L] [IsAlgClosed L] {e : ℕ}

theorem split_roots (f : Polynomial L) (hm : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = e) :
    ∃ r : Fin e → L, Function.Injective r ∧ ∀ i, f.eval (r i) = 0 := by
  classical
  have hc : Fintype.card ↥(f.roots.toFinset) = e := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hd]
  let r := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (r i).val, Subtype.val_injective.comp r.injective, ?_⟩
  intro i
  exact (Polynomial.mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp (r i).property)

end Q473Plus.Effect.Degree

