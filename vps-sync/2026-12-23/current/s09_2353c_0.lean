import Mathlib

namespace Q473.CE74.Tate2353C

variable (A : Type*) [AddCommGroup A]

/-- Geometric points killed by the specified prime power. -/
abbrev Layer (ℓ e : ℕ) := {x : A // (ℓ ^ e : ℕ) • x = 0}

theorem layer_zero (ℓ : ℕ) : Nat.card (Layer A ℓ 0) = 1 := by
  let f : Layer A ℓ 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact (show x.val = 0 by simpa using x.property).symm
      right_inv := by intro u; cases u; rfl }
  rw [Nat.card_congr f]
  simp

/-- Positive-level Tate coordinates in characteristic zero are supplied
only for the actual kernel, with residues represented by Fin. -/
theorem layer_card (g ℓ e : ℕ)
    (tate : 0 < e → Layer A ℓ e ≃ (Fin (2 * g) → Fin (ℓ ^ e))) :
    Nat.card (Layer A ℓ e) = ℓ ^ (2 * g * e) := by
  by_cases he : e = 0
  · subst e
    simp [layer_zero]
  · rw [Nat.card_congr (tate (Nat.pos_of_ne_zero he)), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm e]

theorem primary_bound (g ℓ e : ℕ) (P : AddSubgroup A)
    (killed : ∀ x ∈ P, (ℓ ^ e : ℕ) • x = 0)
    (tate : 0 < e → Layer A ℓ e ≃ (Fin (2 * g) → Fin (ℓ ^ e))) :
    Nat.card P ≤ ℓ ^ (2 * g * e) := by
  by_cases he : e = 0
  · subst e
    haveI : Subsingleton P := by
      constructor
      intro x y
      apply Subtype.ext
      have hx : x.val = 0 := by simpa using killed x.val x.property
      have hy : y.val = 0 := by simpa using killed y.val y.property
      exact hx.trans hy.symm
    have inj : Function.Injective (fun _ : P => ()) := fun _ _ _ => Subsingleton.elim _ _
    simpa using Nat.card_le_card_of_injective (fun _ : P => ()) inj
  · let f : P → Layer A ℓ e := fun x => ⟨x.val, killed x.val x.property⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : Layer A ℓ e => z.val) h)
    letI : Finite (Layer A ℓ e) := Finite.of_injective
      (tate (Nat.pos_of_ne_zero he)) (tate (Nat.pos_of_ne_zero he)).injective
    rw [← layer_card A g ℓ e tate]
    exact Nat.card_le_card_of_injective f hf

end Q473.CE74.Tate2353C
