import Mathlib
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_joint_image_upper {I : Type} [Fintype I] (r : ℕ)
    (q : Polynomial ℝ) (m : ℕ → ℕ) (e deg : I → ℕ)
    (A : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    (V : I → ℕ → Type) [∀ i k, AddCommGroup (V i k)] [∀ i k, Module ℂ (V i k)]
    [∀ i k, FiniteDimensional ℂ (V i k)]
    (res : ∀ k i, A k →ₗ[ℂ] V i k)
    (branch : ∀ i, ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (res k i)) : ℝ) ≤
        ((e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (LinearMap.pi (res k))) : ℝ) ≤
        ((∑ i, e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  classical
  have aux (s : Finset I) : ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, ((∑ i ∈ s, finrank ℂ (LinearMap.range (res k i)) : ℕ) : ℝ) ≤
        ((∑ i ∈ s, e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨E, hE, hsum⟩ := ih
      obtain ⟨F, hF, hf⟩ := branch i
      refine ⟨F + E, lt_of_le_of_lt (degree_add_le _ _) (max_lt hF hE), ?_⟩
      filter_upwards [hsum, hf] with k hk hfk
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add, Nat.cast_add,
        eval_add]
      exact (add_le_add hfk hk).trans (by apply le_of_eq; ring)
  obtain ⟨E, hE, hsum⟩ := aux Finset.univ
  refine ⟨E, hE, ?_⟩
  filter_upwards [hsum] with k hk
  refine le_trans ?_ hk
  let g := LinearMap.pi fun i => (res k i).rangeRestrict
  have hker : LinearMap.ker (LinearMap.pi (res k)) = LinearMap.ker g := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      apply Subtype.ext
      exact congrFun h i
    · intro h
      funext i
      exact congrArg (fun z : LinearMap.range (res k i) => z.val) (congrFun h i)
  have ha := (LinearMap.pi (res k)).finrank_range_add_finrank_ker
  have hb := g.finrank_range_add_finrank_ker
  rw [hker] at ha
  have he := Nat.add_right_cancel (ha.trans hb.symm)
  have hle := (LinearMap.range g).finrank_le
  rw [Module.finrank_pi_fintype] at hle
  exact_mod_cast he.le.trans hle

#print axioms volume_joint_image_upper
end Q473Plus.Cad
