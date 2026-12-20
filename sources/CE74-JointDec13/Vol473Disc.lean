import Mathlib

namespace CEVolume

theorem discRotationData {C D : Type} (σ : Equiv.Perm D) (e deg : C → ℕ)
    (d : ∀ x, Fin (deg x) → D)
    (label : D → Σ x, Fin (deg x)) (u : D → ℂ) (ζ : C → ℂ)
    (primitive : ∀ x, IsPrimitiveRoot (ζ x) (e x))
    (chart : Function.Injective (fun a => (label a, u a)))
    (origin : ∀ x k, label (d x k) = ⟨x,k⟩)
    (punctured : ∀ x k, u (d x k) ≠ 0)
    (stable : ∀ a, label (σ a) = label a)
    (rotate : ∀ a, u (σ a) = ζ (label a).1 * u a) :
    (∀ x k, (σ ^ e x) (d x k) = d x k) ∧
    (∀ x k (a : ℕ), 0 < a → a < e x → (σ ^ a) (d x k) ≠ d x k) ∧
    (∀ x y k l (i : Fin (e x)) (j : Fin (e y)),
      (σ ^ i.val) (d x k) = (σ ^ j.val) (d y l) →
      (⟨x,k⟩ : Σ t, Fin (deg t)) = ⟨y,l⟩) := by
  have iter (x : C) (k : Fin (deg x)) (a : ℕ) :
      label ((σ ^ a) (d x k)) = ⟨x,k⟩ ∧
      u ((σ ^ a) (d x k)) = ζ x ^ a * u (d x k) := by
    induction a with
    | zero => simp [origin]
    | succ a ih =>
      rw [pow_succ']
      change label (σ ((σ ^ a) (d x k))) = _ ∧ u (σ ((σ ^ a) (d x k))) = _
      rw [stable, rotate, ih.1, ih.2, pow_succ', mul_assoc]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x k
    apply chart
    exact Prod.ext ((iter x k (e x)).1.trans (origin x k).symm)
      ((iter x k (e x)).2.trans (by rw [(primitive x).pow_eq_one, one_mul]))
  · intro x k a ha hlt heq
    have h := (iter x k a).2
    rw [heq] at h
    have hp : ζ x ^ a = 1 := mul_right_cancel₀ (punctured x k)
      (h.symm.trans (one_mul _).symm)
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd ha ((primitive x).dvd_of_pow_eq_one a hp))
  · intro x y k l i j h
    exact (iter x k i.val).1.symm.trans ((congrArg label h).trans (iter y l j.val).1)

end CEVolume
