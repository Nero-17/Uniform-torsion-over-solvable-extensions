import Q473VolumeStageSubsequence
open Filter Topology
namespace Q473Plus.Cad

theorem volume_stage_exact_half {Δ : Type} [Group Δ]
    (tower : ℕ → Subgroup Δ) (down : Antitone tower) (b : ℕ)
    (idx : ∀ n, 0 < (tower n).index) (V : ℕ → ENNReal)
    (cL : ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (lower : ENNReal.ofReal (cL / 2) ≤ liminf (fun n =>
      V (φ n) / (((tower (φ n)).comap (tower b).subtype).index : ENNReal)) atTop) :
    ENNReal.ofReal (cL / (2 * ((tower b).index : ℝ))) ≤ liminf (fun n =>
      V (φ n) / ((tower (φ n)).index : ENNReal)) atTop := by
  have hs := volume_stage_subsequence tower down b idx V (cL / 2) φ hφ lower
  have hc : (cL / 2) / ((tower b).index : ℝ) = cL / (2 * ((tower b).index : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [hc] using hs

theorem volume_liminf_no_cofinal_upper (V : ℕ → ENNReal) (A B : ENNReal)
    (hAB : B < A) (hlower : A ≤ liminf V atTop)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hupper : ∀ᶠ k in atTop, V (φ k) ≤ B) : False := by
  obtain ⟨t, ht, hbt⟩ := lt_sSup_iff.mp (hAB.trans_le hlower)
  change ∀ᶠ n in atTop, t ≤ V n at ht
  obtain ⟨k, hk, hu⟩ := ((hφ.eventually ht).and hupper).exists
  exact hbt.not_ge (hk.trans hu)

theorem volume_stage_real_sInf (f : ℕ → ℕ → ℝ) (d : ℕ → ℕ)
    (A : ℝ) (hA : 0 < A) (hd : ∀ n, 0 < d n)
    (lower : ∀ᶠ n in atTop, ENNReal.ofReal A * (d n : ENNReal) ≤
      limsup (fun k => ENNReal.ofReal (f n k)) atTop)
    (bounded : ∀ n, ∃ M : ℝ, ∀ᶠ k in atTop, f n k ≤ M) :
    ∀ᶠ n in atTop, A * (d n : ℝ) ≤ sInf {b : ℝ | ∀ᶠ k in atTop, f n k ≤ b} := by
  filter_upwards [lower] with n hn
  have hd' : (0 : ℝ) < d n := by exact_mod_cast hd n
  apply le_csInf (show {b : ℝ | ∀ᶠ k in atTop, f n k ≤ b}.Nonempty from bounded n)
  intro b hb
  change ∀ᶠ k in atTop, f n k ≤ b at hb
  have hu : limsup (fun k => ENNReal.ofReal (f n k)) atTop ≤ ENNReal.ofReal b := by
    apply sInf_le
    exact hb.mono fun k hk => ENNReal.ofReal_le_ofReal hk
  by_contra! bad
  have small := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hA hd')).2 bad
  rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_natCast] at small
  exact small.not_ge (hn.trans hu)
#print axioms volume_stage_exact_half
#print axioms volume_liminf_no_cofinal_upper
#print axioms volume_stage_real_sInf
end Q473Plus.Cad
