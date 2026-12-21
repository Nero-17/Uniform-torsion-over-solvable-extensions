import Mathlib
open Filter Module
namespace Q473Plus.Cad

theorem volume_ray_joint_tail {I : Type} [Fintype I]
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    {V : ℕ → ℕ → I → Type} [∀ n k i, AddCommGroup (V n k i)]
    [∀ n k i, Module ℂ (V n k i)]
    (res : ∀ n k i, A n k →ₗ[ℂ] V n k i)
    (w : ℕ → ℕ → ℝ) (hw : ∀ n k, 0 ≤ w n k)
    (loss : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      w n k * finrank ℂ (LinearMap.range (res n k i)) < ε)
    (c : ℝ) (peak : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      c - ε < w n k * finrank ℂ (A n k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      c - ε < w n k * finrank ℂ (LinearMap.ker (LinearMap.pi (res n k))) := by
  classical
  have total (s : Finset I) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      w n k * ((∑ i ∈ s, finrank ℂ (LinearMap.range (res n k i)) : ℕ) : ℝ) < ε := by
    induction s using Finset.induction_on with
    | empty =>
      intro ε hε
      exact Eventually.of_forall fun n => Eventually.of_forall fun k => by simpa using hε
    | @insert i s hi ih =>
      intro ε hε
      filter_upwards [loss i (ε/2) (half_pos hε), ih (ε/2) (half_pos hε)] with n hn hs
      filter_upwards [hn, hs] with k hk ht
      rw [Finset.sum_insert hi, Nat.cast_add, mul_add]
      linarith only [hk, ht]
  intro ε hε
  filter_upwards [total Finset.univ (ε/2) (half_pos hε), peak (ε/2) (half_pos hε)]
    with n hn hp
  filter_upwards [hn, hp] with k hk ha
  let g := LinearMap.pi fun i => (res n k i).rangeRestrict
  have hker : LinearMap.ker (LinearMap.pi (res n k)) = LinearMap.ker g := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      apply Subtype.ext
      exact congrFun h i
    · intro h
      funext i
      exact congrArg (fun z : LinearMap.range (res n k i) => z.val) (congrFun h i)
  rw [hker]
  have hle := (LinearMap.range g).finrank_le
  rw [Module.finrank_pi_fintype] at hle
  have hr : (finrank ℂ (LinearMap.range g) : ℝ) ≤
      ((∑ i, finrank ℂ (LinearMap.range (res n k i)) : ℕ) : ℝ) := by exact_mod_cast hle
  have he := congrArg (fun x : ℕ => (x : ℝ)) g.finrank_range_add_finrank_ker
  rw [Nat.cast_add] at he
  rw [← he, mul_add] at ha
  linarith only [ha, hk, mul_le_mul_of_nonneg_left hr (hw n k)]

#print axioms volume_ray_joint_tail
end Q473Plus.Cad
