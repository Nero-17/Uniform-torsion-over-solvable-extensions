import Mathlib

namespace Q473.CE74.Rows2309
open Module

theorem descent {L Ω I J : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [Fintype J] (row : I → J → L) (x : J → Ω) (hx : x ≠ 0)
    (eq : ∀ i, ∑ j, row i j • x j = 0) :
    (∃ b : Set (J → L), b ⊆ Set.range row ∧ b.Finite ∧
      Submodule.span L b = Submodule.span L (Set.range row) ∧
      LinearIndependent L (fun v : b => v.val)) ∧
    ∃ y : J → L, y ≠ 0 ∧ ∀ i, ∑ j, row i j * y j = 0 := by
  classical
  constructor
  · obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent L (Set.range row)
    exact ⟨b, sub, Set.finite_coe_iff.mp li.finite, by exact sp, li⟩
  · let B := Module.Free.chooseBasis L Ω
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨k, hk⟩ : ∃ k, B.repr (x j) k ≠ 0 := by
      by_contra! h
      apply hj
      apply B.repr.injective
      rw [map_zero]
      exact Finsupp.ext h
    let f := B.coord k
    refine ⟨fun a => f (x a), ?_, ?_⟩
    · intro h
      exact hk (congrFun h j)
    · intro i
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg f (eq i)

end Q473.CE74.Rows2309
