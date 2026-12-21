import Q473VolumeStageSubsequence
open Filter Topology
namespace Q473Plus.Cad

theorem volume_tower_excludes_small_models {Δ : Type} [Group Δ]
    (tower : ℕ → Subgroup Δ) (b : ℕ) (pos : ∀ n, 0 < (tower n).index)
    (V : ℕ → ENNReal) {a : ℝ} (ha : 0 < a)
    (lower : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ENNReal.ofReal (a / ((tower b).index : ℝ)) ≤
        liminf (fun n => V (φ n) / ((tower (φ n)).index : ENNReal)) atTop)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    0 < a / (2 * ((tower b).index : ℝ)) ∧
    ∀ᶠ n in atTop, ENNReal.ofReal (a / (2 * ((tower b).index : ℝ))) *
      ((tower (φ n)).index : ENNReal) < V (φ n) := by
  have hpos : (0 : ℝ) < (tower b).index := by exact_mod_cast pos b
  refine ⟨by positivity, ?_⟩
  have sep : ENNReal.ofReal (a / (2 * ((tower b).index : ℝ))) <
      ENNReal.ofReal (a / ((tower b).index : ℝ)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    exact div_lt_div_of_pos_left ha hpos (by linarith)
  have high := sep.trans_le (lower φ hφ)
  by_contra bad
  apply high.not_ge
  apply sSup_le
  intro z hz
  change ∀ᶠ n in atTop, z ≤ V (φ n) / ((tower (φ n)).index : ENNReal) at hz
  by_contra! large
  apply bad
  filter_upwards [hz] with n hn
  by_contra! small
  have nz : ((tower (φ n)).index : ENNReal) ≠ 0 := by exact_mod_cast (pos (φ n)).ne'
  exact large.not_ge (hn.trans ((ENNReal.div_le_iff nz (by simp)).2 small))
#print axioms volume_tower_excludes_small_models
end Q473Plus.Cad
