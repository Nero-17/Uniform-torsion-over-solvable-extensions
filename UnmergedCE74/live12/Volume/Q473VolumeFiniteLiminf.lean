import Mathlib

open Filter Topology
namespace Q473Plus.Cad

/-- A finite positive extended liminf supplies its own frequent real upper bound. -/
theorem finite_volume_real_liminf (a : ℕ → ℝ)
    (pos : 0 < liminf (fun n => ENNReal.ofReal (a n)) atTop)
    (fin : liminf (fun n => ENNReal.ofReal (a n)) atTop ≠ ⊤) :
    0 < liminf a atTop ∧ ∀ᶠ n in atTop, 0 < a n := by
  let L := liminf (fun n => ENNReal.ofReal (a n)) atTop
  obtain ⟨u,hu,huL⟩ := exists_between pos
  have uf : u ≠ ⊤ := (huL.trans_le le_top).ne
  have up : 0 < u.toReal := ENNReal.toReal_pos hu.ne' uf
  have low : ∀ᶠ n in atTop, u.toReal ≤ a n := by
    filter_upwards [eventually_lt_of_lt_liminf huL] with n hn
    have ha : 0 < a n := ENNReal.ofReal_pos.mp (hu.trans hn)
    simpa only [ENNReal.toReal_ofReal ha.le] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le)
  have bd : BddAbove {t : ℝ | ∀ᶠ n in atTop, t ≤ a n} := by
    refine ⟨L.toReal, ?_⟩
    intro t ht
    have h : ENNReal.ofReal t ≤ L := by
      have ev : ∀ᶠ n in atTop, ENNReal.ofReal t ≤ ENNReal.ofReal (a n) :=
        (show ∀ᶠ n in atTop, t ≤ a n from ht).mono fun _ h => ENNReal.ofReal_le_ofReal h
      have hc : liminf (fun _ : ℕ => ENNReal.ofReal t) atTop ≤ L :=
        liminf_le_liminf ev
      simpa using hc
    by_cases ht0 : 0 ≤ t
    · simpa only [ENNReal.toReal_ofReal ht0] using ENNReal.toReal_mono fin h
    · exact (le_of_not_ge ht0).trans ENNReal.toReal_nonneg
  refine ⟨?_, low.mono fun _ h => up.trans_le h⟩
  change 0 < sSup {t : ℝ | ∀ᶠ n in atTop, t ≤ a n}
  exact up.trans_le (le_csSup bd low)

end Q473Plus.Cad
