import Q473Plus.Exact.WeightUniformSmall
import s03_537a_conditional

namespace Q473Plus.Paper537
open NormedSpace Q473Plus.Exact.Words

theorem s03_537a_exp_transport {p d : ℕ} [Fact p.Prime]
    (B Y g Z M : Matrix (Fin d) (Fin d) ℤ_[p])
    (inj : Function.Injective B.mulVec)
    (dy : ∃ W, Y = (p : ℤ_[p])^2 • W)
    (dz : ∃ W, Z = (p : ℤ_[p])^2 • W)
    (hy : Y * B = B * Z) (hg : g * B = B * M)
    (eg : weightOperator p d g = exp (weightOperator p d Y)) :
    weightOperator p d M = exp (weightOperator p d Z) ∧
    Set.range (fun x => M.mulVec x - x) = Set.range Z.mulVec := by
  let ι := weightOperator p d
  have sy : ι Y ∈ Metric.eball (0 : WeightEnd p d)
      (expSeries ℚ_[p] (WeightEnd p d)).radius := by
    obtain ⟨W, hW⟩ := dy
    rw [hW]
    exact weightOperator_small p d W
  have sz : ι Z ∈ Metric.eball (0 : WeightEnd p d)
      (expSeries ℚ_[p] (WeightEnd p d)).radius := by
    obtain ⟨W, hW⟩ := dz
    rw [hW]
    exact weightOperator_small p d W
  have hbase : ι Y * ι B = ι B * ι Z := by rw [← map_mul, hy, map_mul]
  have hp (n : ℕ) : (ι Y)^n * ι B = ι B * (ι Z)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hbase, ← mul_assoc, ih, mul_assoc, pow_succ]
  have he : exp (ι Y) * ι B = ι B * exp (ι Z) := by
    have hs := (expSeries_hasSum_exp_of_mem_ball' (ι Y) sy).mul_right (ι B)
    have ht := (expSeries_hasSum_exp_of_mem_ball' (ι Z) sz).mul_left (ι B)
    apply hs.unique
    simpa only [smul_mul_assoc, mul_smul_comm, hp] using ht
  letI : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  obtain ⟨X,hX⟩ := integral_exp_factor ι (weightOperator_continuous p d) Z dz sz
  let A := 1 + Z * (1 + p • X)
  have ha : exp (ι Z) = ι A := hX
  have ge : ι g = exp (ι Y) := eg
  have hb : B * M = B * A := by
    apply weightOperator_injective p d
    change ι (B * M) = ι (B * A)
    rw [← hg, map_mul, ge, he, ha, map_mul]
  have hm : M = A := by
    apply Matrix.ext
    intro i j
    have eq := congrArg (fun T : Matrix (Fin d) (Fin d) ℤ_[p] =>
      T.mulVec (Pi.single j 1)) hb
    change (B * M).mulVec (Pi.single j 1) = (B * A).mulVec (Pi.single j 1) at eq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at eq
    have col := inj eq
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at col
    exact congrFun col i
  have em : ι M = exp (ι Z) := (congrArg ι hm).trans ha.symm
  exact ⟨em, (difference_range ι (weightOperator_continuous p d)
    (weightOperator_injective p d) Z M dz sz em).2⟩

#print axioms s03_537a_exp_transport
end Q473Plus.Paper537
