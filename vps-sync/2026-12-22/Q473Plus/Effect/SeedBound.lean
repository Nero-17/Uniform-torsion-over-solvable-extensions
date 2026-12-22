import Q473Plus.Effect.SeedQuotient
import Mathlib.Analysis.Polynomial.MahlerMeasure
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial
set_option maxHeartbeats 1200000
theorem seedCoeffBound (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic) (dv : q ∣ p) (i : ℕ) :
    (q.coeff i).natAbs ≤ 2 ^ p.natDegree * ∑ j ∈ p.support, (p.coeff j).natAbs := by
  let v := Int.castRingHom ℂ
  have iso : Isometry v := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    change ‖((x - y : ℤ) : ℂ)‖ = ‖x - y‖
    generalize x - y = z
    simp [Int.norm_eq_abs]
  have hdeg := Polynomial.natDegree_le_of_dvd dv hp.ne_zero
  have hm : q.mapMahlerMeasure v ≤ p.mapMahlerMeasure v := by
    obtain ⟨r,rfl⟩ := dv
    rw [mapMahlerMeasure_mul]
    exact le_mul_of_one_le_right (mapMahlerMeasure_nonneg _ _)
      ((hq.of_mul_monic_left hp).one_le_mapMahlerMeasure v iso)
  have hc : (q.natDegree.choose i : ℝ) ≤ (2 : ℝ) ^ p.natDegree := by
    exact_mod_cast (Nat.choose_le_two_pow _ i).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hdeg)
  have hb : ‖q.coeff i‖ ≤ (2 : ℝ) ^ p.natDegree * ∑ j ∈ p.support, ‖p.coeff j‖ := by
    refine (norm_coeff_le_choose_mul_mapMahlerMeasure v iso i q).trans ?_
    refine mul_le_mul hc (hm.trans ?_) (mapMahlerMeasure_nonneg _ _) (by positivity)
    simpa only [Polynomial.sum_def] using p.mapMahlerMeasure_le_sum_norm_coeff v iso
  have eq (z : ℤ) : ‖z‖ = (z.natAbs : ℝ) := by simp [Int.norm_eq_abs]
  simp only [eq] at hb
  exact_mod_cast hb
#print axioms seedCoeffBound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
