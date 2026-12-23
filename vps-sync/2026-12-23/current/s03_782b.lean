import Mathlib

namespace Q473.CE74.Odd782
open Equiv Equiv.Perm MulAction

/-- Transport the action on the fifteen nonzero vectors across Sp₄(F₂) ≃ S₆. -/
theorem perfect_transitive (X : Type*) [MulAction (Perm (Fin 6)) X]
    [IsPretransitive (Perm (Fin 6)) X] (size : Nat.card X = 15) :
    commutator (alternatingGroup (Fin 6)) = ⊤ ∧
      ∀ x y : X, ∃ a : alternatingGroup (Fin 6), (a.val • x) = y := by
  refine ⟨commutator_alternatingGroup_eq_top (by simp), ?_⟩
  intro x y
  obtain ⟨g, hg⟩ := exists_smul_eq (Perm (Fin 6)) x y
  rcases Int.units_eq_one_or (sign g) with even | odd
  · exact ⟨⟨g, mem_alternatingGroup.mpr even⟩, hg⟩
  have step : ¬ stabilizer (Perm (Fin 6)) x ≤ alternatingGroup (Fin 6) := by
    intro le
    have h := Subgroup.index_dvd_of_le le
    rw [alternatingGroup.index_eq_two, index_stabilizer_of_transitive, size] at h
    exact (by decide : ¬ (2 : ℕ) ∣ 15) h
  obtain ⟨s, hs, ho⟩ := Set.not_subset.mp (show ¬ (↑(stabilizer (Perm (Fin 6)) x) :
    Set (Perm (Fin 6))) ⊆ ↑(alternatingGroup (Fin 6)) from step)
  have os : sign s = -1 := (Int.units_eq_one_or (sign s)).resolve_left
    (fun e => ho (mem_alternatingGroup.mpr e))
  refine ⟨⟨g*s, mem_alternatingGroup.mpr (by simp [map_mul, odd, os])⟩, ?_⟩
  change (g*s) • x = y
  rw [mul_smul, show s • x = x from hs, hg]

end Q473.CE74.Odd782
#print axioms Q473.CE74.Odd782.perfect_transitive
