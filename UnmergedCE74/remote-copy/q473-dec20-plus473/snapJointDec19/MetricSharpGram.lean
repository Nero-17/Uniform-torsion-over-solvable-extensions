import Q473Plus.Effect.GramHadamard
import Q473Plus.Effect.GramVolume

namespace Q473Plus.Effect.RankTables
open Module

set_option maxHeartbeats 1000000 in
theorem sharp_metric_gram {L W : Type} [AddCommGroup L]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ}
    (basis : Basis (Fin k) ℤ L) (b : Fin k → L)
    (ind : ∀ c : Fin k → ℤ, (∑ i, c i • b i) = 0 → c = 0)
    (f : L →+ W) (p : L →+ L →+ ℤ)
    (innerp : ∀ x y, (p x y : ℝ) = inner ℝ (f x) (f y))
    (r : ℝ) (hr : 0 ≤ r) (short : ∀ i, ‖f (b i)‖ ≤ r) :
    ((Matrix.of fun i j => p (basis i) (basis j)).det.natAbs : ℝ) ≤ (r^2)^k := by
  let E := basis.equivFun.toAddEquiv
  let D := Matrix.of fun i t => E (b t) i
  have hd : D.det ≠ 0 := by
    intro h
    obtain ⟨c,hc,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hc
    apply ind
    apply E.injective
    rw [map_zero,map_sum]
    simp only [map_zsmul]
    refine Eq.trans ?_ ker
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,
      Matrix.mulVec,dotProduct,D,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have lower : (1 : ℝ) ≤ |(D.det : ℝ)| := by
    have h : 1 ≤ D.det.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hd)
    simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr h
  let j := f.comp E.symm.toAddMonoidHom
  have hb (i : Fin k) : j (Pi.single i 1) = f (basis i) := by
    change f (E.symm _) = _
    congr 1
    exact E.symm_apply_eq.mpr (by funext t; simp [E,Pi.single_apply,eq_comm])
  have eq : Matrix.gram ℝ (fun i : Fin k => j (Pi.single i 1)) =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i t => p (basis i) (basis t)) := by
    ext i t
    rw [Matrix.gram_apply,hb,hb,← innerp]
    rfl
  have h := gram_hadamard gram_volume_le j D
  rw [eq,← RingHom.map_det] at h
  have bound : (∏ t, ‖j (fun l => D l t)‖) ≤ r^k := by
    have hcol (t : Fin k) : ‖j (fun l => D l t)‖ ≤ r := by
      change ‖f (E.symm (E (b t)))‖ ≤ r
      rw [AddEquiv.symm_apply_apply]
      exact short t
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun t => ‖j (fun l => D l t)‖) (g := fun _ => r)
      (fun _ _ => norm_nonneg _) (fun t _ => hcol t)
  have hs := (le_mul_of_one_le_left (Real.sqrt_nonneg _) lower).trans (h.trans bound)
  have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (abs_nonneg _), ← pow_mul, Nat.mul_comm k 2, pow_mul] at hs2
  simpa [Nat.cast_natAbs] using hs2

end Q473Plus.Effect.RankTables
