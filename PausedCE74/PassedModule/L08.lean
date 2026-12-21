import K08
import Q473Plus.Lie.Newton

namespace Q473Plus.Lie

theorem fixed_homotopy_iterate_bounds
    {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (F : X → Y) (D : X → X →+ Y) (E : X → Y →+ Z)
    (P : Y →+ X) (Q : Z →+ Y) (quad : X → Y)
    (U : ℤ → AddSubgroup X) (V : ℤ → AddSubgroup Y)
    (hu : Antitone U) (hv : Antitone V)
    (x : X) (s : ℤ) (hs : 0 ≤ s) (initial : F x ∈ V (10 * s))
    (expansion : ∀ y v, F (y - v) = F y - D y v + quad v)
    (closed : ∀ y, E y (F y) = 0)
    (loss : ∀ r z, z ∈ V r → P z ∈ U (r - s))
    (quadratic : ∀ r v, v ∈ U r → quad v ∈ V (2 * r))
    (split : ∀ r z, z ∈ V r → D x (P z) + Q (E x z) - z ∈ V (r + 4 * s))
    (variation : ∀ y, y - x ∈ U (9 * s) → ∀ r z, z ∈ V r →
      (D y (P z) + Q (E y z)) - (D x (P z) + Q (E x z)) ∈ V (r + 8 * s)) :
    ∀ j : ℕ, let y := (fun z => z - P (F z))^[j] x;
      (y - x ∈ U (9 * s) ∧ F y ∈ V ((10 + 4 * (j : ℤ)) * s)) ∧
        P (F y) ∈ U ((9 + 4 * (j : ℤ)) * s) := by
  let u : ℕ → X := fun j => (fun z => z - P (F z))^[j] x
  have nextU (j : ℕ) : u (j+1) = u j - P (F (u j)) :=
    Function.iterate_succ_apply' _ _ _
  refine residual_correction_linear_bounds s hs
    (fun j r => u j - x ∈ U (9 * s) ∧ F (u j) ∈ V r)
    (fun j r => P (F (u j)) ∈ U r) ⟨?_, initial⟩ ?_
  · change x - x ∈ U (9 * s)
    rw [sub_self]
    exact (U _).zero_mem
  intro j r hr h
  have hp := loss r _ h.2
  refine ⟨hp, ?_⟩
  change u (j+1) - x ∈ U (9 * s) ∧ F (u (j+1)) ∈ _
  rw [nextU]
  constructor
  · rw [sub_right_comm]
    exact (U _).sub_mem h.1 (hu (show 9 * s ≤ r - s by omega) hp)
  · refine residual_step F D E P Q quad (u j) _ (expansion _) (closed _) ?_ ?_
    · have delta := variation (u j) h.1 r _ h.2
      have weak := hv (show r + 4 * s ≤ r + 8 * s by omega) delta
      have sum := (V (r + 4 * s)).add_mem weak (split r _ h.2)
      rw [sub_add_sub_cancel] at sum
      exact hv (min_le_left (r + 4 * s) (2 * r - 2 * s)) sum
    · have sq := quadratic (r - s) _ hp
      rw [mul_sub] at sq
      exact hv (min_le_right (r + 4 * s) (2 * r - 2 * s)) sq

end Q473Plus.Lie
