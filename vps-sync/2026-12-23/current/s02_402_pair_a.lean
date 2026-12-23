import Mathlib

namespace Q473.CE74.NormalizedOrbit
universe u v

variable {State : Type u} [Fintype State] {I : Type v}

theorem bounded_collision (orbit : ℕ → State) (N : ℕ) :
    ∃ a p : ℕ, N ≤ a ∧ 0 < p ∧ a + p ≤ N + Fintype.card State ∧
      orbit (a + p) = orbit a := by
  let sample : Fin (Fintype.card State + 1) → State := fun i => orbit (N + i.val)
  have small : Fintype.card State < Fintype.card (Fin (Fintype.card State + 1)) := by
    simp
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt sample small
  change orbit (N + i.val) = orbit (N + j.val) at he
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · refine ⟨N + i.val, j.val - i.val, by omega, by omega, by omega, ?_⟩
    rw [show N + i.val + (j.val - i.val) = N + j.val by omega]
    exact he.symm
  · refine ⟨N + j.val, i.val - j.val, by omega, by omega, by omega, ?_⟩
    rw [show N + j.val + (i.val - j.val) = N + i.val by omega]
    exact he

theorem simultaneous_period (step : State → State) (orbit : ℕ → State)
    (N : ℕ) (update : ∀ h ≥ N, orbit (h + 1) = step (orbit h))
    (correction : State → I → ℤ) :
    ∃ a p : ℕ, N ≤ a ∧ 0 < p ∧ a + p ≤ N + Fintype.card State ∧
      ∀ h ≥ a, orbit (h + p) = orbit h ∧
        ∀ i, correction (orbit (h + p)) i = correction (orbit h) i := by
  obtain ⟨a, p, ha, hp, hb, hc⟩ := bounded_collision orbit N
  refine ⟨a, p, ha, hp, hb, ?_⟩
  intro h hh
  have eq : orbit (h + p) = orbit h := by
    induction h, hh using Nat.le_induction with
    | base => exact hc
    | succ h hh ih =>
      rw [show h + 1 + p = h + p + 1 by omega, update (h + p) (by omega),
        update h (by omega), ih]
  exact ⟨eq, fun i => congrArg (fun s => correction s i) eq⟩

theorem depth_corrections (step : State → State) (orbit : ℕ → State)
    (N : ℕ) (update : ∀ h ≥ N, orbit (h + 1) = step (orbit h))
    (correction : State → I → ℤ) (depth : ℕ → I → ℤ)
    (recurrence : ∀ h ≥ N, ∀ i, depth (h + 1) i =
      2 * depth h i + correction (orbit h) i) :
    ∃ a p : ℕ, N ≤ a ∧ 0 < p ∧ a + p ≤ N + Fintype.card State ∧
      ∀ h ≥ a, orbit (h + p) = orbit h ∧ ∀ i,
        correction (orbit (h + p)) i = correction (orbit h) i ∧
        depth (h + p + 1) i - 2 * depth (h + p) i =
          depth (h + 1) i - 2 * depth h i := by
  obtain ⟨a, p, ha, hp, hb, period⟩ := simultaneous_period step orbit N update correction
  refine ⟨a, p, ha, hp, hb, ?_⟩
  intro h hh
  obtain ⟨hs, hu⟩ := period h hh
  refine ⟨hs, fun i => ⟨hu i, ?_⟩⟩
  rw [recurrence (h + p) (by omega) i, recurrence h (by omega) i, hu i]
  ring

end Q473.CE74.NormalizedOrbit
