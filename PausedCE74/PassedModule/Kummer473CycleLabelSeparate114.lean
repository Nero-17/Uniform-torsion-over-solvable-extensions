import Kummer473CycleEncodingInj110
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem cycleLabelSeparate114 {K : Type} [Field K] {C : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (points : Finset C) (e : C → ℕ)
    {S : Type} (loop : Equiv.Perm S)
    (base : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S)
    (label : S → Option (Σ x : C, Fin (Module.finrank K (C.residueField x))))
    (invariant : ∀ z, label (loop z) = label z)
    (initial : ∀ x ∈ points, ∀ j, label (base x j) = some ⟨x,j⟩) :
    ∀ x ∈ points, ∀ y ∈ points, ∀ j k, ∀ i : Fin (e x), ∀ l : Fin (e y),
      (loop ^ i.val) (base x j) = (loop ^ l.val) (base y k) →
      (⟨x,j⟩ : Σ z : C, Fin (Module.finrank K (C.residueField z))) = ⟨y,k⟩ := by
  have stable (n : ℕ) (z : S) : label ((loop ^ n) z) = label z := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      exact (invariant ((loop ^ n) z)).trans ih
  intro x hx y hy j k i l h
  have hh := congrArg label h
  rw [stable, stable, initial x hx j, initial y hy k] at hh
  exact Option.some.inj hh

end Q473.Kummer473
