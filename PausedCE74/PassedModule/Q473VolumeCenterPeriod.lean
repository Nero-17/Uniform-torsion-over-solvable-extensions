import Q473VolumeCenterCycleGlue
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_center_period {S C : Type} (P : C → Type) (e : C → ℕ)
    [∀ c, NeZero (e c)] (σ : Equiv.Perm S) (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, σ (chart c p j).val = (chart c p (j + 1)).val)
    (c : C) (p : P c) (j : Fin (e c)) (m : ℕ) :
    (σ ^ m) (chart c p j).val = (chart c p j).val ↔ e c ∣ m := by
  have iter : ∀ k : ℕ, (σ ^ k) (chart c p j).val = (chart c p (j + (k : Fin (e c)))).val := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, turn, Nat.cast_succ, ← add_assoc]
  rw [iter, Subtype.val_inj, (chart c p).injective.eq_iff, add_eq_left]
  rw [Fin.ext_iff, Fin.val_natCast, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]

#print axioms volume_center_period
end Q473Plus.Cad