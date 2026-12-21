import TraceFactor06
import TraceBettiTotal08
import TraceMarked04

namespace Q473Plus.Lie.Primes
open Q473.ModelBridge Q473.Variety Matrix

theorem trace_frame_outer09 {K N L : Type} [Field K] [Fintype N] [DecidableEq N]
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
    {E' : Subalgebra ℂ (Matrix N N ℂ)}
    (P Q : Matrix N N ℂ) (inv : Q * P = 1)
    (image : (E' : Set (Matrix N N ℂ)) = (fun a => P * a * Q) '' (E : Set _))
    (u v : N → L)
    (hx : vecMulVec u v ∈ Submodule.span L (f.mapMatrix '' (E' : Set (Matrix N N ℂ)))) :
    vecMulVec u v = 0 := by
  have hp (i : Fin n) : 0 < t i * s i := by
    obtain ⟨hg, dim, excluded⟩ := ((w i).noCM h).dimensions
    exact Nat.zero_lt_of_lt (Q473.Rank.multiplicity_gt_one_of_no_cm hg dim excluded)
  have hb := trace_unit_bases_ce74 E e (fun i => t i * s i) hp mul orth diag mem sp
  obtain ⟨hb', moved, tr, _⟩ := trace_betti_total08 hb P Q inv image
    (fun i => t i * s i) (fun i a => e i a a) total diag
  have prod (X Y : Matrix N N ℂ) :
      P * X * Q * (P * Y * Q) = P * (X * Y) * Q := by
    simp only [← mul_assoc]
    rw [mul_assoc (P * X) Q P, inv, mul_one]
  refine trace_factor_outer_ce74 f h w hd (fun i a b => P * e i a b * Q)
    ?_ ?_ moved tr ?_ ?_ u v hx
  · intro i a b c k
    rw [prod, mul]
    split <;> simp
  · intro i j hij a b c k
    rw [prod, orth i j hij, mul_zero, zero_mul]
  · intro i a b
    exact hb'.basis_mem ⟨i,a,b⟩
  · intro X hX
    change X ∈ (E' : Set _) at hX
    rw [image] at hX
    obtain ⟨Y,hY,rfl⟩ := hX
    obtain ⟨c,hc⟩ := sp Y hY
    refine ⟨c, ?_⟩
    rw [hc]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

#print axioms trace_frame_outer09
end Q473Plus.Lie.Primes
