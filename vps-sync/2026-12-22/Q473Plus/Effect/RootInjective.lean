import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree

variable {L : Type} [Field L] {e : ℕ}

theorem roots_injective (roots : Fin e → L) (hr : Function.Injective roots)
    (p q : Polynomial L) (hp : p.degree < e) (hq : q.degree < e)
    (h : ∀ i, p.eval (roots i) = q.eval (roots i)) : p = q := by
  classical
  by_contra hne
  have hn : p - q ≠ 0 := sub_ne_zero.mpr hne
  have sub : Finset.univ.image roots ⊆ (p - q).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot,
      Polynomial.eval_sub, h i, sub_self]
  have lower : e ≤ (p - q).natDegree := by
    calc
      e = (Finset.univ.image roots).card := by
        rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
      _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card sub
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := Polynomial.card_roots' _
  have upper : (p - q).degree < e :=
    lt_of_le_of_lt (Polynomial.degree_sub_le p q) (max_lt hp hq)
  rw [Polynomial.degree_eq_natDegree hn] at upper
  exact (not_lt_of_ge lower) (WithBot.coe_lt_coe.mp upper)

end Q473Plus.Effect.Degree

