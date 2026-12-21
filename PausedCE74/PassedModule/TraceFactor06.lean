import TraceCM05
import TraceMarked04

namespace Q473Plus.Lie.Primes
open Q473.ModelBridge Q473.Variety Matrix

theorem trace_factor_outer_ce74 {K N L : Type} [Field K] [Fintype N] [DecidableEq N]
    [Field L] (f : ℂ →+* L) {E : Subalgebra ℂ (Matrix N N ℂ)}
    {A : AbelianVariety K} (h : NoGeometricCMFactor A)
    {n : ℕ} {d gX t s deg : Fin n → ℕ}
    (w : ∀ i, FactorWitness A (gX i) (t i) (s i) (deg i))
    (hd : ∀ i, 0 < d i)
    (e : ∀ i, Fin (d i) → Fin (d i) → Matrix N N ℂ)
    (mul : ∀ i a b c k, e i a b * e i c k = if b = c then e i a k else 0)
    (orth : ∀ i j, i ≠ j → ∀ a b c k, e i a b * e j c k = 0)
    (total : ∑ i, ∑ a, e i a a = 1)
    (diag : ∀ i a, (e i a a).trace = ((t i * s i : ℕ) : ℂ))
    (mem : ∀ i a b, e i a b ∈ E)
    (sp : ∀ x ∈ E, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ r, c r • e r.1 r.2.1 r.2.2)
    (u v : N → L)
    (hx : vecMulVec u v ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))) :
    vecMulVec u v = 0 := by
  have count : ∑ i, d i * (t i * s i) = Fintype.card N := by
    have hc := congrArg Matrix.trace total
    simp only [Matrix.trace_sum, diag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.trace_one] at hc
    exact_mod_cast hc
  refine trace_marked_outer_ce74 f (Fintype.card N) e (fun i => t i * s i)
    ?_ mul orth total diag mem sp u v hx
  intro i
  obtain ⟨hp, dim, excluded⟩ := ((w i).noCM h).dimensions
  refine ⟨Q473.Rank.multiplicity_gt_one_of_no_cm hp dim excluded, ?_⟩
  have hle : d i * (t i * s i) ≤ Fintype.card N := by
    rw [← count]
    exact Finset.single_le_sum (f := fun j => d j * (t j * s j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hmul : t i * s i ≤ d i * (t i * s i) := by
    calc
      t i * s i = 1 * (t i * s i) := (one_mul _).symm
      _ ≤ d i * (t i * s i) := Nat.mul_le_mul_right _ (hd i)
  omega

#print axioms trace_factor_outer_ce74
end Q473Plus.Lie.Primes

