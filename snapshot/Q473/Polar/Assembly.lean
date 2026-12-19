import Q473.Polar.Bridge
import Q473.Polar.Basis
import Q473.Polar.Trace
import Q473.Polar.Cauchy

namespace Q473.Polar

/-- The rational algebras and sets of marked points may vary with the
member of the family. Only the numerical bounds are fixed. -/
theorem finite_rings_of_marked_intersections {ι : Type*}
    (R A Y : ι → Type*) [∀ i, Ring (R i)] [∀ i, NormedRing (A i)]
    [∀ i, Algebra ℚ (A i)] [∀ i, FiniteDimensional ℚ (A i)] [∀ i, Finite (Y i)]
    (f : ∀ i, R i →+* A i) (hinj : ∀ i, Function.Injective (f i))
    (pair : ∀ i, A i →ₗ[ℚ] A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x y : R i), ∃ z : ℤ, pair i (f i x) (f i y) = (z : ℚ))
    (hcauchy : ∀ i (x y : A i), |(pair i x y : ℝ)| ≤ ‖x‖ * ‖y‖)
    (hdef : ∀ i (x : A i), pair i x x = 0 → x = 0)
    (C cap : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (hcard : ∀ i, Nat.card (Y i) ≤ C)
    (hpos : ∀ i, 0 < Module.finrank ℚ (A i))
    (hcap : ∀ i, Module.finrank ℚ (A i) ≤ cap)
    (μ : ι → ℕ → ℝ) (first : ∀ i, μ i 1 ≤ U)
    (minima : ∀ i k, 1 ≤ k → k < Module.finrank ℚ (A i) → μ i k < μ i (k + 1) →
      MinimaRanks (f i).toAddMonoidHom.range k (μ i k) (μ i (k + 1)))
    (last : ∀ i, Module.finrank ℚ (A i) ≤ Module.finrank ℚ
      (shortSpan (f i).toAddMonoidHom.range (μ i (Module.finrank ℚ (A i)))))
    (construct : ∀ (P : ℕ), 1 ≤ P → ∀ i k, 1 ≤ k → k < Module.finrank ℚ (A i) →
      (P : ℝ) ^ 2 * max (μ i k) U < μ i (k + 1) →
      Nonempty (MarkedIntersections (Y i) (f i).toAddMonoidHom.range k P (μ i k))) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  obtain ⟨P, s, hP, hs⟩ := choose_marks C
  obtain ⟨D, hD⟩ := exists_int_gt (((P : ℝ) ^ 2) ^ (cap - 1) * U)
  have hbound (i : ι) : μ i (Module.finrank ℚ (A i)) ≤ (D : ℝ) :=
    (uniform_minimum_of_marked_intersections (hcard i) (μ i) (hpos i) (hcap i)
      hU (first i) (minima i) s hP hs (construct P hP i)).trans hD.le
  apply finite_ring_representatives_of_bounded_rank R
    (fun i => Module.finrank ℚ (A i)) cap hcap
  intro k
  have basis_exists (i : {j // Module.finrank ℚ (A j) = k.val}) :
      ∃ b : Module.Basis (Fin k.val) ℚ (A i.val),
        ∀ l, b l ∈ (f i.val).toAddMonoidHom.range ∧ ‖b l‖ ≤ (D : ℝ) := by
    have hlast := last i.val
    rw [i.property] at hlast
    obtain ⟨b, hb⟩ := short_basis_of_last_minimum i.property hlast
    refine ⟨b, fun l => ⟨(hb l).1, (hb l).2.trans ?_⟩⟩
    exact (congrArg (μ i.val) i.property).symm.le.trans (hbound i.val)
  choose b hb using basis_exists
  exact finite_ring_representatives_of_trace
    (fun i : {j // Module.finrank ℚ (A j) = k.val} => R i.val)
    (fun i => A i.val) b (fun i => f i.val) (fun i => hinj i.val)
    (fun i l => (hb i l).1) D (fun i l => (hb i l).2)
    (fun i => pair i.val) (fun i => hint i.val)
    (fun i => hcauchy i.val) (fun i => hdef i.val)


/-- A sufficient geometric input independent of any gap assumption.
A marking construction is needed for each proper span of short vectors
that contains the identity. -/
theorem finite_trace_rings {ι : Type*}
    (R A Y : ι → Type*) [∀ i, Ring (R i)] [∀ i, NormedRing (A i)]
    [∀ i, Algebra ℚ (A i)] [∀ i, FiniteDimensional ℚ (A i)] [∀ i, Finite (Y i)]
    [∀ i, Nontrivial (A i)]
    (f : ∀ i, R i →+* A i) (hinj : ∀ i, Function.Injective (f i))
    (pair : ∀ i, A i →ₗ[ℚ] A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x y : R i), ∃ z : ℤ, pair i (f i x) (f i y) = (z : ℚ))
    (hsym : ∀ i (x y : A i), pair i x y = pair i y x)
    (hnorm : ∀ i (x : A i), (pair i x x : ℝ) = ‖x‖ ^ 2)
    (hspan : ∀ i, Submodule.span ℚ ((f i).toAddMonoidHom.range : Set (A i)) = ⊤)
    (C cap : ℕ) (U : ℝ) (hU : 0 ≤ U) (hone : ∀ i, ‖(1 : A i)‖ ≤ U)
    (hcard : ∀ i, Nat.card (Y i) ≤ C)
    (hcap : ∀ i, Module.finrank ℚ (A i) ≤ cap)
    (construct : ∀ (P : ℕ), 1 ≤ P → ∀ i k (r : ℝ), 1 ≤ k →
      k < Module.finrank ℚ (A i) →
      Module.finrank ℚ (shortSpan (f i).toAddMonoidHom.range r) = k →
      (1 : A i) ∈ shortSpan (f i).toAddMonoidHom.range r →
      Nonempty (MarkedIntersections (Y i) (f i).toAddMonoidHom.range k P r)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  have hu (i : ι) : (1 : A i) ∈ (f i).toAddMonoidHom.range := ⟨1, map_one (f i)⟩
  have hsq (i : ι) : ∀ x ∈ (f i).toAddMonoidHom.range, ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hint i x x
    have heq : (z : ℝ) = ‖f i x‖ ^ 2 := by
      rw [← hnorm, hz]
      norm_cast
    have hz₀ : (0 : ℝ) ≤ z := by rw [heq]; exact sq_nonneg _
    have hpos : 0 ≤ z := by exact_mod_cast hz₀
    refine ⟨z.toNat, ?_⟩
    change ‖f i x‖ ^ 2 = _
    rw [← heq, ← Int.cast_natCast, Int.toNat_of_nonneg hpos]
  have hdef (i : ι) (x : A i) (h : pair i x x = 0) : x = 0 := by
    have hz := hnorm i x
    rw [h, Rat.cast_zero] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz.symm)
  apply finite_rings_of_marked_intersections R A Y f hinj pair hint
    (fun i => rational_trace_cauchy (pair i) (hsym i) (hnorm i)) hdef
    C cap U hU hcard (fun _ => Module.finrank_pos) hcap
    (fun i => latticeMinimum (f i).toAddMonoidHom.range)
    (fun i => (first_latticeMinimum_le (hsq i) (hu i) one_ne_zero).trans (hone i))
    (fun i _ _ hk hlt => latticeMinimum_ranks (hspan i) (hsq i) hk hlt)
    (fun i => latticeMinimum_attained (hspan i) le_rfl)
  intro P hP i k hk hlt gap
  have hreal : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hs : latticeMinimum (f i).toAddMonoidHom.range k <
      latticeMinimum (f i).toAddMonoidHom.range (k + 1) :=
    ((le_max_left _ U).trans (le_mul_of_one_le_left
      (hU.trans (le_max_right _ _)) (one_le_pow₀ hreal))).trans_lt gap
  have hr := latticeMinimum_ranks (hspan i) (hsq i) hlt hs
  apply construct P hP i k _ hk hlt (hr.finrank_shortSpan hs)
  exact hr.distinguished_mem (hu i) (one_le_pow₀ hreal)
    ((mul_le_mul_of_nonneg_left (max_le_max le_rfl (hone i))
      (sq_nonneg (P : ℝ))).trans_lt gap)

end Q473.Polar
