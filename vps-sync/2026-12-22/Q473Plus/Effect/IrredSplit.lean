import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem irred_iff_no_split {J k : Type} [Field k] (F : MvPolynomial J k)
    (pos : 0 < F.totalDegree) :
    Irreducible F ↔ ∀ d e : ℕ, 0 < d → 0 < e → F.totalDegree = d+e →
      ¬ ∃ p q : MvPolynomial J k, p.totalDegree = d ∧ q.totalDegree = e ∧ p*q = F := by
  have nonunit (p : MvPolynomial J k) (h : 0 < p.totalDegree) : ¬ IsUnit p :=
    fun u => h.ne' (isUnit_iff_totalDegree_of_isReduced.mp u).2
  have positive (p : MvPolynomial J k) (hp : p ≠ 0) (hu : ¬ IsUnit p) :
      0 < p.totalDegree := by
    apply Nat.pos_of_ne_zero
    intro h
    have hc := totalDegree_eq_zero_iff_eq_C.mp h
    apply hu
    refine isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr ?_, h⟩
    intro hz
    exact hp (hc.trans (by rw [hz, map_zero]))
  constructor
  · rintro hi d e hd he _ ⟨p,q,rfl,rfl,hpq⟩
    exact (hi.isUnit_or_isUnit hpq.symm).elim (nonunit p hd) (nonunit q he)
  · intro h
    refine ⟨nonunit F pos, ?_⟩
    intro p q hpq
    by_contra! hn
    have hf : F ≠ 0 := fun hz => pos.ne' (by rw [hz, totalDegree_zero])
    have hne := mul_ne_zero_iff.mp (show p*q ≠ 0 from hpq ▸ hf)
    exact h _ _ (positive p hne.1 hn.1) (positive q hne.2 hn.2)
      (by rw [hpq, totalDegree_mul_of_isDomain hne.1 hne.2]) ⟨p,q,rfl,rfl,hpq.symm⟩

#print axioms irred_iff_no_split
end Q473Plus.Effect.Atlas.Query
