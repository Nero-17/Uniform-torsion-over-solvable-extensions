import Mathlib

namespace Q473.SpanDescent

def j {n : Type*} (x : n → ℚ) : n → ℝ := fun i => (x i : ℝ)

private theorem retraction : ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  let f : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hf (q : ℚ) : f q = (q : ℝ) := by
    change algebraMap ℚ ℝ q = _
    simp
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := s.exists_extend
  refine ⟨p, fun q => ?_⟩
  rw [← hf]
  have h : p (f q) = s (f.rangeRestrict q) :=
    LinearMap.congr_fun hp (f.rangeRestrict q)
  rw [h]
  have e : f (s (f.rangeRestrict q)) = f q :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict q))
  simpa only [hf, Rat.cast_inj] using e

theorem span_mem_descent {n : Type*} (A : Set (n → ℚ)) (x : n → ℚ)
    (hx : j x ∈ Submodule.span ℝ (j '' A)) : x ∈ Submodule.span ℚ A := by
  obtain ⟨p, hp⟩ := retraction
  have descend (y : n → ℝ) (hy : y ∈ Submodule.span ℝ (j '' A)) :
      ∀ c : ℝ, (fun i => p (c * y i)) ∈ Submodule.span ℚ A := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro c
      have e : (fun i => p (c * j a i)) = (p c) • a := by
        funext i
        change p (c * (a i : ℝ)) = p c * a i
        have eq : c * (a i : ℝ) = a i • c := by
          rw [Algebra.smul_def, mul_comm c]
          simp
        rw [eq, map_smul, smul_eq_mul, mul_comm]
      rw [e]
      exact (Submodule.span ℚ A).smul_mem _ (Submodule.subset_span ha)
    | zero =>
      intro c
      have ez : (fun i : n => p (c * (0 : n → ℝ) i)) = 0 := by
        funext i
        simp
      rw [ez]
      exact (Submodule.span ℚ A).zero_mem
    | add y z _ _ ih jh =>
      intro c
      simp only [Pi.add_apply, mul_add, map_add]
      exact
        (Submodule.span ℚ A).add_mem (ih c) (jh c)
    | smul d y _ ih =>
      intro c
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using ih (c*d)
  have ex : (fun i => p (1 * j x i)) = x := by
    funext i
    rw [one_mul]
    exact hp (x i)
  have h := descend (j x) hx 1
  rw [ex] at h
  exact h

end Q473.SpanDescent
