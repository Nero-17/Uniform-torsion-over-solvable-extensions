import Q473Plus.Lie.Expsum
import Q473Plus.Lie.HighDisk
import Q473Plus.Lie.DiskIdentity
namespace Q473Plus.Lie
open Q473Plus.Exact NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [IsUltrametricDist A]

theorem disk_exp_sum {a : ℕ → A} (ha : Summable a)
    (h : ∀ n, ‖a n‖ ≤ ((p : ℝ)⁻¹)^2) :
    diskSeries (fun t : ℚ_[p] => exp (∑' n, t^n • a n)) := by
  obtain ⟨b,hb,e⟩ := Words.exp_scalar_expansion p ha h
  refine ⟨b,fun t ht => ?_⟩
  dsimp only
  rw [e t ht]
  apply Summable.hasSum
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Metric.tendsto_nhds] at *
  intro ε hε
  filter_upwards [hb ε hε] with i hi
  simp only [dist_zero_right] at *
  apply lt_of_le_of_lt _ hi
  apply (norm_smul_le _ _).trans
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ht

theorem radius_extension (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (bound : ∀ x ∈ P, ‖x‖ ≤ ((p : ℝ)⁻¹)^2)
    (F : FormalMultilinearSeries ℚ_[p] (A × A) A)
    (hd : dynkinExpansion B F)
    (g low : A × A → A)
    (analytic : ∀ᶠ z in 𝓝 (0 : A × A), HasSum (fun n => F n fun _ => z)
      (matrixLog hr (g z) - low z))
    (right : ∀ᶠ z in 𝓝 (0 : A × A), exp (matrixLog hr (g z)) = g z) :
    ∃ I : Type, ∀ x ∈ P, ∀ y ∈ P,
      diskSeries (fun t : ℚ_[p] => g (t • (x,y))) →
      ∀ l : ℕ → A, (∀ n, l n ∈ P) →
      (∀ t : ℚ_[p], HasSum (fun n => t^n • l n) (low (t • (x,y)))) →
      ∃ (w : A) (f : I → A), w ∈ P ∧ exp (w + low (x,y)) = g (x,y) ∧
        HasSum f w ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i) := by
  obtain ⟨I,hI⟩ := high_disk B jac P fg power F hd
  refine ⟨I,?_⟩
  intro x hx y hy dg l hl sums
  let a := fun n => F n (fun _ => (x,y))
  obtain ⟨ha,mem,f,hs,hf⟩ := hI x hx y hy
  have sl : HasSum l (low (x,y)) := by simpa using sums 1
  have d := disk_exp_sum (p := p) (ha.add sl.summable) (fun n => bound _ (P.add_mem (mem n) (hl n)))
  have lim : Tendsto (fun t : ℚ_[p] => t • (x,y)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Tendsto (fun t : ℚ_[p] => t) (𝓝 0) (𝓝 0) from tendsto_id).smul_const (x,y)
  have eq := disk_unique d dg (by
    filter_upwards [lim.eventually analytic,lim.eventually right] with t ht hr'
    have e : HasSum (fun n => t^n • a n) (matrixLog hr (g (t • (x,y))) - low (t • (x,y))) := by
      convert ht using 1
      funext n
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,a] using ((F n).map_smul_univ (fun _ => t) (fun _ => (x,y))).symm
    have u := e.add (sums t)
    rw [sub_add_cancel] at u
    simp only [Pi.add_apply,smul_add]
    change exp (∑' n, (t^n • a n + t^n • l n)) = g (t • (x,y))
    rw [u.tsum_eq,hr'])
  refine ⟨∑' n, a n,f,?_,?_,hs,hf⟩
  · exact (Submodule.isCompact_of_fg fg).isClosed.mem_of_tendsto ha.hasSum
      (Eventually.of_forall fun s => P.sum_mem (fun i _ => mem i))
  · simpa only [one_smul,one_pow,Pi.add_apply,ha.tsum_add sl.summable,sl.tsum_eq,a] using eq
end Q473Plus.Lie
