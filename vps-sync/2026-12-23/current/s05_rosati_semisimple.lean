import s05_regtrace_radical
import s05_regtrace_split

namespace Q473.CE74.RegularTrace1506

variable {A H : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem rosati_semisimple (ρ : A →+* Module.End ℝ H) (faithful : Function.Injective ρ)
    (σ : A → A)
    (adj : ∀ x u v, inner ℝ (ρ x u) v = inner ℝ u (ρ (σ x) v)) :
    IsSemisimpleRing A := by
  by_contra hn
  obtain ⟨⟨x, hx, hne⟩, right, nil⟩ := radical_for_reject hn
  obtain ⟨n, hn'⟩ := nil _ (right x hx (σ x))
  let f := ρ (x * σ x)
  have action (u : H) : f u = ρ x (ρ (σ x) u) := by
    unfold f
    exact DFunLike.congr_fun (map_mul ρ x (σ x)) u
  have ker (u : H) (hu : f u = 0) : ρ (σ x) u = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← adj x, ← action, hu, inner_zero_left]
  have step (u : H) (hu : f (f u) = 0) : f u = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      inner ℝ (f u) (f u) = inner ℝ (ρ x (ρ (σ x) u)) (f u) :=
        congrArg (fun z => inner ℝ z (f u)) (action u)
      _ = 0 := by rw [adj, ker _ hu, inner_zero_right]
  have descend : ∀ m : ℕ, f ^ (m + 1) = 0 → f = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro he
      apply ih
      apply LinearMap.ext
      intro u
      rw [pow_succ']
      change f ((f ^ m) u) = 0
      apply step
      rw [pow_succ', pow_succ' f m] at he
      exact DFunLike.congr_fun he u
  have hpow : f ^ n = 0 := by
    unfold f
    rw [← map_pow, hn', map_zero]
  have hf := descend n (by rw [pow_succ, hpow, zero_mul])
  have hz (u : H) : ρ (σ x) u = 0 := ker u (by rw [hf]; rfl)
  apply hne
  apply faithful
  rw [map_zero]
  apply LinearMap.ext
  intro u
  change ρ x u = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [adj, hz, inner_zero_right]

theorem rosati_principalRightSplit (ρ : A →+* Module.End ℝ H) (faithful : Function.Injective ρ)
    (σ : A → A)
    (adj : ∀ x u v, inner ℝ (ρ x u) v = inner ℝ u (ρ (σ x) v)) :
    ∀ x : A, ∃ p : A → A, (∀ a b, p (a * b) = p a * b) ∧
      (∀ a, ∃ b, p a = x * b) ∧ (∀ b, p (x * b) = x * b) := by
  letI := rosati_semisimple ρ faithful σ adj
  exact principalRightSplit

#print axioms rosati_semisimple
#print axioms rosati_principalRightSplit
end Q473.CE74.RegularTrace1506
