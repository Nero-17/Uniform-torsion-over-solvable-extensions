import TowerVol24Roots
import Mathlib

namespace CEVolume

theorem discRotationCard {C D : Type} [Fintype C] [Fintype D]
    (σ : Equiv.Perm D) (e deg : C → ℕ) [∀ x, NeZero (e x)]
    (d : ∀ x, Fin (deg x) → D)
    (label : D → Σ x, Fin (deg x)) (u : D → ℂ) (ζ : C → ℂ)
    (primitive : ∀ x, IsPrimitiveRoot (ζ x) (e x))
    (chart : Function.Injective (fun a => (label a, u a)))
    (origin : ∀ x k, label (d x k) = ⟨x,k⟩)
    (punctured : ∀ x k, u (d x k) ≠ 0)
    (stable : ∀ a, label (σ a) = label a)
    (rotate : ∀ a, u (σ a) = ζ (label a).1 * u a)
    (c : (Σ x, Fin (deg x)) → ℂ)
    (fiber : ∀ a, u a ^ e (label a).1 = c (label a)) :
    ∑ x, e x * deg x = Fintype.card D := by
  let base : (Σ x, Fin (deg x)) → ℂ := fun t => u (d t.1 t.2)
  have hn (t) : base t ≠ 0 := punctured t.1 t.2
  have hb (t : Σ x, Fin (deg x)) : base t ^ e t.1 = c t := by
    obtain ⟨x,k⟩ := t
    have h := fiber (d x k)
    rw [origin] at h
    exact h
  let z := fun a => u a / base (label a)
  have root (a) : z a ^ e (label a).1 = 1 := by
    unfold z
    rw [div_pow, fiber, ← hb]
    exact div_self (pow_ne_zero _ (hn _))
  have unique (a b) (h : label a = label b) (hz : z a = z b) : a = b := by
    unfold z at hz
    rw [h] at hz
    have hu := congrArg (fun v : ℂ => v * base (label b)) hz
    simp only [div_mul_cancel₀ _ (hn (label b))] at hu
    exact chart (Prod.ext h hu)
  have unit (x) (k : Fin (deg x)) : ∃ a, label a = ⟨x,k⟩ ∧ z a = 1 := by
    refine ⟨d x k, origin x k, ?_⟩
    unfold z
    rw [origin]
    exact div_self (punctured x k)
  have action (a) : z (σ a) = ζ (label a).1 * z a := by
    unfold z
    rw [stable, rotate, mul_div_assoc]
  obtain ⟨E, _⟩ := Q473Plus.Cad.tower_vol24_roots σ e deg ζ primitive label z
    root unique unit stable action
  simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_congr E

end CEVolume
