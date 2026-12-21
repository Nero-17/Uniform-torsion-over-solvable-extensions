import Q473VolumeSharpJointRetainedTail
import Q473VolumeLocalHilbert
open Filter Module Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_sharp_joint_marked_retained {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (m ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    {A B : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (B n k)] [∀ n k, Module ℂ (B n k)]
    (res : ∀ n k, A n k →ₗ[ℂ] B n k)
    (hm : Tendsto m atTop atTop) (bd : ∀ i, (q i).natDegree ≤ r)
    (ray : ℕ → ℕ → J → ℕ)
    (cost : ∀ n k, finrank ℂ (LinearMap.range (res n k)) ≤
      ∑ i, m k * ray n k i)
    (localBound : ∀ n i, ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (ray n k i : ℝ) ≤
        ((Finset.univ.filter (marked n i)).card : ℝ) * (q i).eval (m k : ℝ) + E.eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ᶠ n in atTop, ∀ᶠ k in atTop, 3 * c / 2 ≤
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ n) (ψ k)) / d (φ n)) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, c <
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) / d (φ n) := by
  classical
  choose E hE hloc using localBound
  refine volume_sharp_joint_retained_tail r q intersection lead marked E hE d φ hφ mass hd m ψ hψ
    res ?_ hc peak
  intro n t ht
  let p (i : J) := Polynomial.C ((Finset.univ.filter (marked n i)).card : ℝ) * q i + E n i
  have deg (i : J) : (p i).natDegree ≤ r :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (bd i))
      (Polynomial.natDegree_le_of_degree_le (hE n i).le))
  have lim : Tendsto (fun k => ∑ i, ((r+1).factorial : ℝ) *
      ((p i).eval (m k : ℝ) / (m k : ℝ)^r)) atTop
      (𝓝 (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tower_poly_normalized hm (p i) r (deg i)).const_mul _
  filter_upwards [hm.eventually (eventually_gt_atTop 0), Filter.eventually_all.mpr (hloc n),
    lim.eventually (gt_mem_nhds ht)] with k hk he hl
  refine lt_of_le_of_lt ?_ hl
  have hcost : (finrank ℂ (LinearMap.range (res n k)) : ℝ) ≤
      ∑ i, (m k : ℝ) * (ray n k i : ℝ) := by exact_mod_cast cost n k
  refine le_trans (mul_le_mul_of_nonneg_left hcost (by positivity)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (ray n k i : ℝ) ≤ (p i).eval (m k : ℝ) := by
    simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using he i
  have hm0 : (m k : ℝ) ≠ 0 := by positivity
  calc
    _ = ((r+1).factorial : ℝ) * ((ray n k i : ℝ) / (m k : ℝ)^r) := by
      rw [pow_succ]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hi (by positivity)) (by positivity)

#print axioms volume_sharp_joint_marked_retained
end Q473Plus.Cad
