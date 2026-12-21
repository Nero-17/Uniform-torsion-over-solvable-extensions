import Q473VolumeNormalRotatedSheetRatio
open Filter Topology
namespace Q473Plus.Cad

theorem volume_stage_subsequence {Δ : Type} [Group Δ]
    (T : ℕ → Subgroup Δ) (anti : Antitone T) (b : ℕ)
    (pos : ∀ n, 0 < (T n).index)
    (V : ℕ → ENNReal) (a : ℝ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (lower : ENNReal.ofReal a ≤ liminf (fun n =>
      V (φ n) / (((T (φ n)).comap (T b).subtype).index : ENNReal)) atTop) :
    ENNReal.ofReal (a / (T b).index) ≤ liminf (fun n =>
      V (φ n) / ((T (φ n)).index : ENNReal)) atTop := by
  have hb : (0 : ℝ) < (T b).index := by exact_mod_cast pos b
  have hn : ((T b).index : ENNReal) ≠ 0 := by exact_mod_cast (pos b).ne'
  have ht : ((T b).index : ENNReal) ≠ ⊤ := by simp
  rw [ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_natCast]
  apply (ENNReal.div_le_iff hn ht).2
  refine lower.trans ?_
  apply sSup_le
  intro c hc
  apply (ENNReal.div_le_iff hn ht).1
  apply le_sSup
  change ∀ᶠ n in atTop, c / ((T b).index : ENNReal) ≤
    V (φ n) / ((T (φ n)).index : ENNReal)
  change ∀ᶠ n in atTop, c ≤
    V (φ n) / (((T (φ n)).comap (T b).subtype).index : ENNReal) at hc
  filter_upwards [hc, hφ.eventually (eventually_ge_atTop b)] with n hlo hge
  have eq : (T (φ n)).index =
      ((T (φ n)).comap (T b).subtype).index * (T b).index :=
    (Subgroup.relIndex_mul_index (anti hge)).symm
  have hr : 0 < ((T (φ n)).comap (T b).subtype).index := by
    have hp := pos (φ n)
    rw [eq] at hp
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul] at hp
    exact (lt_irrefl 0) hp
  have hr' : (((T (φ n)).comap (T b).subtype).index : ENNReal) ≠ 0 := by
    exact_mod_cast hr.ne'
  have hf : ((T (φ n)).index : ENNReal) ≠ 0 := by exact_mod_cast (pos (φ n)).ne'
  have hmul (x y : ENNReal) (k : ℕ) (hk : (k : ENNReal) ≠ 0) :
      x ≤ y / k ↔ x * k ≤ y := by
    rw [ENNReal.le_div_iff_mul_le] <;> simp [hk]
  apply (hmul _ _ _ hf).2
  rw [eq, Nat.cast_mul, mul_comm _ ((T b).index : ENNReal), ← mul_assoc]
  have hc' : c / ((T b).index : ENNReal) * (T b).index ≤ c :=
    (hmul _ _ _ hn).1 le_rfl
  refine le_trans ?_ ((hmul _ _ _ hr').1 hlo)
  gcongr
#print axioms volume_stage_subsequence
end Q473Plus.Cad
