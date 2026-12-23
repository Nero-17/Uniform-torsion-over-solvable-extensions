import s08_2225_quotact
import s08_2225_solvquot
import s08_2225_liealgclosed

namespace Q473.Cyclic2225
open LieAlgebra

theorem cyclicweight
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (L : Type*) [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [LieRingModule L V] [LieModule K L V]
    (N : ℕ) (v : V) (hv : v ≠ 0)
    (hkill : ∀ x ∈ derivedSeries K L N, ⁅x, v⁆ = 0) :
    ∃ (χ : Module.Dual K L) (w : ↥(LieSubmodule.lieSpan K L ({v} : Set V))),
      w ≠ 0 ∧ ∀ x : L, ⁅x, w⁆ = χ x • w := by
  let C := LieSubmodule.lieSpan K L ({v} : Set V)
  let I := derivedSeries K L N
  have hvC : v ∈ C := by
    dsimp only [C]
    apply LieSubmodule.subset_lieSpan
    exact Set.mem_singleton v
  letI : Nontrivial C := ⟨⟨⟨v, hvC⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  obtain ⟨B, pull, comm⟩ := derived_quotient_action K L N v hkill
  letI : LieRingModule (L ⧸ I) C := {
    bracket := fun a w => B a w
    add_lie := by
      intro a b w
      change B (a + b) w = B a w + B b w
      rw [map_add] <;> rfl
    lie_add := fun a w z => map_add (B a) w z
    leibniz_lie := by
      intro a b w
      exact (sub_eq_iff_eq_add.mp (comm a b w).symm) }
  letI : LieModule K (L ⧸ I) C := {
    smul_lie := by
      intro t a w
      change B (t • a) w = t • B a w
      rw [map_smul] <;> rfl
    lie_smul := fun t a w => map_smul (B a) t w }
  letI : LieAlgebra.IsSolvable (L ⧸ I) := Q473.CE74.SolvQuot.quotient_solvable K L N
  obtain ⟨χ, w, hw, he⟩ := Q473.CE74.s08_2225_liealgclosed K (L ⧸ I) C
  refine ⟨χ.comp I.mkQ.toLinearMap, w, hw, ?_⟩
  intro x
  have h : B (I.mkQ x) w = χ (I.mkQ x) • w := he (I.mkQ x)
  rw [pull x] at h
  exact h

end Q473.Cyclic2225

#print axioms Q473.Cyclic2225.cyclicweight
