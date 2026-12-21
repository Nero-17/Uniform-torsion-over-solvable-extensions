import Q473VolumeEnvelopeRank
import Q473VolumeSharpJointRetainedTail
import Q473VolumeLocalHilbert
open Filter Module Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_envelope_marked {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d m ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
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
    (cL : ℝ) (f : ℕ → ℕ → ℝ)
    (peak : ℕ → ℕ → ℝ)
    (hp : ∀ n, Tendsto (peak n) atTop (𝓝 ((d n : ℝ) * cL)))
    (env : ∀ n, ∀ᶠ k in atTop, peak n k ≤ ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
      finrank ℂ (A n (ψ k)))
    (dim : ∀ n k, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (LinearMap.ker (res n k)) ≤ f n (m k))
    (hne : ∀ n, {x : ℝ | ∀ᶠ j in atTop, f n j ≤ x}.Nonempty) :
    ∀ n, (d n : ℝ) * cL - ((r+1 : ℕ) : ℝ) *
      (∑ i, intersection i * ((Finset.univ.filter (marked n i)).card : ℝ)) ≤
        sInf {x : ℝ | ∀ᶠ j in atTop, f n j ≤ x} := by
  classical
  choose E hE hloc using localBound
  intro n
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
  have eq : (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r) =
      ((r+1 : ℕ) : ℝ) * (∑ i, intersection i *
        ((Finset.univ.filter (marked n i)).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : (E n i).coeff r = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hE n i)
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, hz, add_zero,
      Nat.factorial_succ, Nat.cast_mul, ← lead i]
    ring
  rw [eq] at lim
  refine volume_envelope_rank (res n) r m ψ hm hψ _ _ _ (f n) (peak n) (hp n) (env n) lim ?_ (dim n) (hne n)
  filter_upwards [hm.eventually (eventually_gt_atTop 0), Filter.eventually_all.mpr (hloc n)]
    with k hk he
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

#print axioms volume_envelope_marked
end Q473Plus.Cad
