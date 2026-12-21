import Q473VolumePositiveTail
open Filter Topology
namespace Q473Plus.Cad

theorem volume_frequent_section_tail (f : ℕ → ℕ → ENNReal) {a : ℝ} (ha : 0 < a)
    (lower : ENNReal.ofReal a ≤ liminf (fun n => limsup (f n) atTop) atTop) :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ENNReal.ofReal a ≤
      liminf (fun n => limsup (f (φ n)) atTop) atTop) ∧
    ∀ b : ENNReal, b < ENNReal.ofReal a → ∀ᶠ n in atTop,
      ∀ N : ℕ, ∃ j ≥ N, 0 < j ∧ b < f n j := by
  refine ⟨(volume_positive_tail_and_subsequences ha lower).2, ?_⟩
  intro b hb
  obtain ⟨t, ht, hbt⟩ := lt_sSup_iff.mp (hb.trans_le lower)
  change ∀ᶠ n in atTop, t ≤ limsup (f n) atTop at ht
  filter_upwards [ht] with n hn
  intro N
  by_contra! bad
  have upper : limsup (f n) atTop ≤ b := by
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop (max N 1)] with j hj
    exact bad j (by omega) (by omega)
  exact hbt.not_ge (hn.trans upper)
#print axioms volume_frequent_section_tail
end Q473Plus.Cad
