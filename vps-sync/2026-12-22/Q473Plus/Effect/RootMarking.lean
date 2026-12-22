import Mathlib

namespace Q473Plus.Effect.RankTables

theorem root_marking_of_primitive {L : Type*} [Field L] {N : ℕ} [NeZero N]
    {ζ : L} (hζ : IsPrimitiveRoot ζ N) :
    ∃ χ : ZMod N ≃+ Additive (rootsOfUnity N L), ((χ 1).toMul.val : L) = ζ := by
  have hu := hζ.isUnit_unit (NeZero.ne N)
  rw [← hu.zpowers_eq]
  refine ⟨hu.zmodEquivZPowers, ?_⟩
  have e := hu.zmodEquivZPowers_apply_natCast 1
  rw [Nat.cast_one] at e
  rw [e]
  change (((hζ.isUnit (NeZero.ne N)).unit ^ 1 : Lˣ) : L) = ζ
  rw [pow_one]
  rfl

theorem root_marking (K : Type*) [Field K] [CharZero K] (N : ℕ) (hN : 0 < N) :
    ∃ χ : ZMod N ≃+ Additive (rootsOfUnity N (AlgebraicClosure K)),
      IsPrimitiveRoot ((χ 1).toMul.val : AlgebraicClosure K) N := by
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) N
  obtain ⟨χ, hχ⟩ := root_marking_of_primitive hζ
  exact ⟨χ, hχ.symm ▸ hζ⟩

end Q473Plus.Effect.RankTables
