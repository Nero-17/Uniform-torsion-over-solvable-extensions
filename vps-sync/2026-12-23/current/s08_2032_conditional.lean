import Mathlib

namespace Q473Plus.S08

/-- Subspace formulation. D is the derived series, R the derived
series of the radical. The inner maps act on subspaces by direct image. -/
theorem conditional2032 {L I G : Type*} [CompleteLattice L]
    (N : ℕ) (image : I → L) (inner : G → L → L) (ideal : L → Prop)
    (comm : L → L) (D R : ℕ → L) (levi : L) (dim : L → ℕ)
    (mapSum : ∀ g, inner g (⨆ i, image i) = ⨆ i, inner g (image i))
    (compose : ∀ g i, ∃ j, inner g (image i) = image j)
    (differentiate : ∀ U, (∀ g, inner g U ≤ U) → ideal U)
    (roots : levi ≤ ⨆ i, image i)
    (split : ⊤ ≤ levi ⊔ R 0)
    (mono : Monotone comm)
    (modIdeal : ∀ U V, ideal U → comm (U ⊔ V) ≤ U ⊔ comm V)
    (perfect : ∀ i, image i ≤ comm (image i))
    (base : D 0 = ⊤) (step : ∀ n, D (n+1) = comm (D n))
    (radStep : ∀ n, R (n+1) = comm (R n))
    (solvable : ∀ n, R n ≠ ⊥ → R (n+1) < R n)
    (zero : comm ⊥ = ⊥)
    (strict : StrictMono dim) (bound : dim ⊤ ≤ N) :
    ideal (⨆ i, image i) ∧ D N = ⨆ i, image i := by
  let U := ⨆ i, image i
  have hU : ideal U := by
    apply differentiate
    intro g
    unfold U
    rw [mapSum]
    apply iSup_le
    intro i
    obtain ⟨j, hj⟩ := compose g i
    rw [hj]
    exact le_iSup image j
  have upper : ∀ n, D n ≤ U ⊔ R n := by
    intro n
    induction n with
    | zero =>
      rw [base]
      exact split.trans (sup_le_sup_right roots _)
    | succ n ih =>
      rw [step, radStep]
      exact (mono ih).trans (modIdeal U (R n) hU)
  have drop : ∀ n, R n ≠ ⊥ → dim (R n) + n ≤ N := by
    intro n
    induction n with
    | zero =>
      intro _
      exact (strict.monotone le_top).trans bound
    | succ n ih =>
      intro hn
      have hp : R n ≠ ⊥ := by
        intro he
        apply hn
        rw [radStep, he, zero]
      have hd := strict (solvable n hp)
      have hb := ih hp
      omega
  have endRad : R N = ⊥ := by
    by_contra h
    have hd := strict (bot_lt_iff_ne_bot.mpr h)
    have hb := drop N h
    omega
  refine ⟨hU, le_antisymm ?_ ?_⟩
  · simpa only [endRad, sup_bot_eq] using upper N
  · apply iSup_le
    intro i
    have lower : ∀ n, image i ≤ D n := by
      intro n
      induction n with
      | zero => rw [base]; exact le_top
      | succ n ih =>
        rw [step]
        exact (perfect i).trans (mono ih)
    exact lower N

end Q473Plus.S08
