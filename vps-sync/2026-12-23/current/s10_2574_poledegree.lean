import Mathlib

namespace Q473.CE74.PoleDegree
open Polynomial

theorem poleDegree {p P : Polynomial ℚ} {S : PowerSeries ℚ} {D : ℕ}
    (hp : p ≠ 0) (hlt : p.rootMultiplicity 1 < D)
    (hd : (1 - PowerSeries.X)^D * S = (p : PowerSeries ℚ))
    (hev : ∀ᶠ n : ℕ in Filter.atTop, PowerSeries.coeff n S = P.eval (n : ℚ)) :
    P ≠ 0 ∧ P.natDegree + 1 + p.rootMultiplicity 1 = D ∧
    (D - p.rootMultiplicity 1 = 1 → ∃ c : ℚ, c ≠ 0 ∧ P = C c) ∧
    (∀ d : ℕ, d + 1 = D - p.rootMultiplicity 1 →
      (d : WithBot ENat) = (P.natDegree : WithBot ENat)) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hev
  have hs : (p : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ D).val = S := by
    rw [← hd, mul_comm (_ ^ D) S, mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ D,
      (PowerSeries.invOneSubPow ℚ D).inv_val, mul_one]
  have he : P = hilbertPoly p D := by
    apply eq_hilbertPoly_of_forall_coeff_eq_eval N
    intro n hn
    rw [hs]
    exact hN n hn.le
  have hdeg : P.natDegree = D - p.rootMultiplicity 1 - 1 := by
    rw [he]
    exact natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hp hlt
  have hnz : P ≠ 0 := by
    intro hz
    have ht : ((PowerSeries.trunc N S : Polynomial ℚ) : PowerSeries ℚ) = S := by
      ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split
      · rfl
      · rename_i h
        rw [hN n (le_of_not_gt h), hz, eval_zero]
    have ep : p = (1 - X)^D * PowerSeries.trunc N S := by
      apply Polynomial.coe_injective ℚ
      have hsub : ((1 - X : Polynomial ℚ) : PowerSeries ℚ) =
          ((1 : Polynomial ℚ) : PowerSeries ℚ) - ((X : Polynomial ℚ) : PowerSeries ℚ) :=
        map_sub (Polynomial.coeToPowerSeries.ringHom : Polynomial ℚ →+* PowerSeries ℚ) 1 X
      rw [Polynomial.coe_mul, Polynomial.coe_pow, hsub, Polynomial.coe_one, Polynomial.coe_X, ht]
      exact hd.symm
    apply (not_le_of_gt hlt)
    apply (Polynomial.le_rootMultiplicity_iff hp).2
    refine ⟨(-1)^D * PowerSeries.trunc N S, ?_⟩
    rw [← mul_assoc, ← mul_pow, C_1, mul_neg_one, neg_sub]
    exact ep
  refine ⟨hnz, by omega, ?_, ?_⟩
  · intro h
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := P) (by omega)
    refine ⟨_, ?_, hc⟩
    intro hz
    exact hnz (hc.trans (by rw [hz, C_0]))
  · intro d h
    have e : d = P.natDegree := by omega
    rw [e]

end Q473.CE74.PoleDegree
