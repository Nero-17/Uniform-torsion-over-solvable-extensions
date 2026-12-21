import Q473VolumeNormalRotatedSheetRatio
open Filter Topology
namespace Q473Plus.Cad

theorem volume_eventual_stage_half {Δ : Type} [Group Δ]
    (T : ℕ → Subgroup Δ) (anti : Antitone T) (b : ℕ)
    (pos : ∀ n, 0 < (T n).index)
    (V : ℕ → ENNReal) (a : ℝ)
    (lower : ∀ᶠ n in atTop, ENNReal.ofReal (a / 2) ≤
      V n / (((T n).comap (T b).subtype).index : ENNReal)) :
    ∀ᶠ n in atTop, ENNReal.ofReal (a / (2 * ((T b).index : ℝ))) ≤
      V n / ((T n).index : ENNReal) := by
  have hc : a / 2 / ((T b).index : ℝ) = a / (2 * ((T b).index : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  filter_upwards [lower, eventually_ge_atTop b] with n hlo hge
  rw [← hc]
  have hb : (0 : ℝ) < (T b).index := by exact_mod_cast pos b
  have hn : ((T b).index : ENNReal) ≠ 0 := by exact_mod_cast (pos b).ne'
  have ht : ((T b).index : ENNReal) ≠ ⊤ := by simp
  rw [ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_natCast]
  let c := ENNReal.ofReal (a / 2)
  have eq : (T n).index =
      ((T n).comap (T b).subtype).index * (T b).index :=
    (Subgroup.relIndex_mul_index (anti hge)).symm
  have hr : 0 < ((T n).comap (T b).subtype).index := by
    have hp := pos n
    rw [eq] at hp
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul] at hp
    exact (lt_irrefl 0) hp
  have hr' : (((T n).comap (T b).subtype).index : ENNReal) ≠ 0 := by
    exact_mod_cast hr.ne'
  have hf : ((T n).index : ENNReal) ≠ 0 := by exact_mod_cast (pos n).ne'
  have hmul (x y : ENNReal) (k : ℕ) (hk : (k : ENNReal) ≠ 0) :
      x ≤ y / k ↔ x * k ≤ y := by
    rw [ENNReal.le_div_iff_mul_le] <;> simp [hk]
  apply (hmul _ _ _ hf).2
  rw [eq, Nat.cast_mul, mul_comm _ ((T b).index : ENNReal), ← mul_assoc]
  have hc' : c / ((T b).index : ENNReal) * (T b).index ≤ c :=
    (hmul _ _ _ hn).1 le_rfl
  refine le_trans ?_ ((hmul _ _ _ hr').1 hlo)
  gcongr
#print axioms volume_eventual_stage_half
end Q473Plus.Cad
