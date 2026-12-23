import Mathlib

namespace Q473.X1264

open Module

theorem descend {G H L : Type*} [Group G] [Group H] [Group L]
    (r : G →* H) (ρ : G →* L) (onto : Function.Surjective r)
    (kernel : r.ker = ρ.ker) :
    ∃ j : H →* L, Function.Injective j ∧ ∀ g, j (r g) = ρ g := by
  let s := Function.surjInv onto
  have hs : ∀ x, r (s x) = x := Function.surjInv_eq onto
  have iffEq (x y : G) : ρ x = ρ y ↔ r x = r y := by
    rw [ρ.eq_iff, r.eq_iff, kernel]
  let j : H →* L :=
    { toFun := fun h => ρ (s h)
      map_one' := by
        change ρ (s 1) = 1
        exact ((iffEq _ 1).mpr ((hs 1).trans (map_one r).symm)).trans (map_one ρ)
      map_mul' := by
        intro x y
        change ρ (s (x * y)) = ρ (s x) * ρ (s y)
        rw [← map_mul, iffEq, map_mul, hs, hs, hs] }
  refine ⟨j, ?_, ?_⟩
  · intro x y h
    exact (hs x).symm.trans (((iffEq (s x) (s y)).mp h).trans (hs y))
  · intro g
    exact (iffEq _ _).mpr (hs (r g))

abbrev LevelGL (a N : ℕ) := Matrix.GeneralLinearGroup (Fin (2 * a)) (ZMod N)

-- E is the same torsion field in both towers. The matrix action is in
-- any chosen basis of the free N-torsion module.
theorem degree (F E C : Type*) [Field F] [Field E] [Field C]
    [CharZero F] [CharZero E] [CharZero C]
    [Algebra F E] [Algebra C E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] [FiniteDimensional C E]
    [IsGalois F E] (a N : ℕ) [NeZero N] [IsCyclotomicExtension {N} ℚ C]
    {G : Type*} [Group G] (r : G →* (E ≃ₐ[F] E)) (ρ : G →* LevelGL a N)
    (onto : Function.Surjective r) (kernel : r.ker = ρ.ker) :
    (∃ j : (E ≃ₐ[F] E) →* LevelGL a N, Function.Injective j ∧ ∀ g, j (r g) = ρ g) ∧
    finrank C E ≤ finrank ℚ F * Nat.card (LevelGL a N) / N.totient := by
  obtain ⟨j, hj, e⟩ := descend r ρ onto kernel
  refine ⟨⟨j, hj, e⟩, ?_⟩
  have bound : finrank F E ≤ Nat.card (LevelGL a N) := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective j hj
  apply (Nat.le_div_iff_mul_le (Nat.totient_pos.mpr (NeZero.pos N))).mpr
  rw [Nat.mul_comm (finrank C E), ← IsCyclotomicExtension.Rat.finrank N C,
    Module.finrank_mul_finrank, ← Module.finrank_mul_finrank ℚ F E]
  exact Nat.mul_le_mul_left _ bound

end Q473.X1264

