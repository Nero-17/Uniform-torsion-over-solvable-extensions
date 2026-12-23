import Mathlib

open CategoryTheory
open scoped CategoryTheory.AddMonObj

namespace Q473.OverNsmul

variable {C : Type*} [Category* C] {S : C}
    [CartesianMonoidalCategory (Over S)] [BraidedCategory (Over S)]
    (A : Over S) [AddGrpObj A] [IsCommAddMonObj A]

/-- The sum of copies of the identity in the group of A-valued points. -/
noncomputable def twice (N : ℕ) : A ⟶ A := (2 * N) • (𝟙 A)

theorem isHom (N : ℕ) : IsAddMonHom (twice A N) := by
  have h : ∀ n : ℕ, IsAddMonHom (n • (𝟙 A)) := by
    intro n
    induction n with
    | zero =>
      rw [zero_smul, CategoryTheory.Hom.zero_def]
      infer_instance
    | succ n ih =>
      rw [succ_nsmul, CategoryTheory.Hom.add_def]
      letI : IsAddMonHom (n • (𝟙 A)) := ih
      infer_instance
  exact h (2 * N)

theorem onPoints (N : ℕ) {T : Over S} (x : T ⟶ A) :
    x ≫ twice A N = (2 * N) • x := by
  have h : ∀ n : ℕ, x ≫ (n • (𝟙 A)) = n • x := by
    intro n
    induction n with
    | zero => rw [zero_smul, zero_smul, AddMonObj.comp_zero]
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, AddMonObj.comp_add, ih, Category.comp_id]
  exact h (2 * N)

end Q473.OverNsmul
