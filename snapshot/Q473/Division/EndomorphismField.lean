import Mathlib

/-!
# Index of the subgroup fixing the endomorphism lattice

In an integral basis, reduction modulo three gives a matrix for each element of
the action image. Injectivity on the image is the arithmetic input.
-/

namespace Q473.Division

/-- A continuous action whose image is distinguished by rank-`r` matrices
modulo three has a closed kernel of index at most `3 ^ (r ^ 2)`. -/
theorem endomorphismField_index_bound {G A : Type*} [Group G] [Group A]
    [TopologicalSpace G] [TopologicalSpace A] [T1Space A]
    (ρ : G →* A) (hρ : Continuous ρ) (r : ℕ)
    (red : ρ.range → Fin r → Fin r → ZMod 3) (hred : Function.Injective red) :
    IsClosed (ρ.ker : Set G) ∧ ρ.ker.FiniteIndex ∧ ρ.ker.index ≤ 3 ^ (r ^ 2) := by
  have : Finite ρ.range := Finite.of_injective red hred
  refine ⟨?_, inferInstance, ?_⟩
  · change IsClosed (ρ ⁻¹' ({1} : Set A))
    exact isClosed_singleton.preimage hρ
  · rw [Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective red hred).trans_eq ?_
    have h3 : Nat.card (ZMod 3) = 3 := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, h3, ← pow_mul, pow_two]

end Q473.Division
