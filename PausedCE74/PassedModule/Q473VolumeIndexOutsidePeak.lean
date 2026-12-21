import Q473VolumeFlagNormalQuotientSections
open Filter Topology
namespace Q473Plus.Cad

theorem volume_index_outside_peak (f : ℕ → ℝ) (d : ℕ) (hd : 0 < d) :
    limsup (fun j => ENNReal.ofReal (f j / d)) atTop =
      limsup (fun j => ENNReal.ofReal (f j)) atTop / (d : ENNReal) := by
  have hn : (d : ENNReal) ≠ 0 := by exact_mod_cast hd.ne'
  have ht : (d : ENNReal) ≠ ⊤ := by simp
  have eq (j : ℕ) : ENNReal.ofReal (f j / d) = ENNReal.ofReal (f j) / d := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hd : 0 < (d : ℝ))]
    simp
  have hdiv (a b : ENNReal) : a ≤ b / (d : ENNReal) ↔ a * d ≤ b := by
    rw [ENNReal.le_div_iff_mul_le] <;> simp [hn, ht]
  apply le_antisymm
  · apply (hdiv _ _).2
    apply le_sInf
    intro b hb
    change ∀ᶠ j in atTop, ENNReal.ofReal (f j) ≤ b at hb
    apply (hdiv _ _).1
    apply sInf_le
    change ∀ᶠ j in atTop, ENNReal.ofReal (f j / d) ≤ b / d
    filter_upwards [hb] with j hj
    rw [eq]
    exact ENNReal.div_le_div_right hj _
  · apply le_sInf
    intro b hb
    change ∀ᶠ j in atTop, ENNReal.ofReal (f j / d) ≤ b at hb
    apply (ENNReal.div_le_iff hn ht).2
    apply sInf_le
    change ∀ᶠ j in atTop, ENNReal.ofReal (f j) ≤ b * d
    filter_upwards [hb] with j hj
    rw [eq] at hj
    exact (ENNReal.div_le_iff hn ht).1 hj
#print axioms volume_index_outside_peak
end Q473Plus.Cad
