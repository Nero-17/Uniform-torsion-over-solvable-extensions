import TowerVol24Cycle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Q473Plus.Cad
open Fin.CommRing

theorem tower_vol24_roots {S C : Type} (p : Equiv.Perm S)
    (e deg : C → ℕ) [∀ x, NeZero (e x)]
    (ζ : C → ℂ) (primitive : ∀ x, IsPrimitiveRoot (ζ x) (e x))
    (tag : S → Σ x, Fin (deg x)) (z : S → ℂ)
    (root : ∀ s, z s ^ e (tag s).1 = 1)
    (unique : ∀ s t, tag s = tag t → z s = z t → s = t)
    (unit : ∀ x (k : Fin (deg x)), ∃ s, tag s = ⟨x,k⟩ ∧ z s = 1)
    (fixed : ∀ s, tag (p s) = tag s)
    (rotate : ∀ s, z (p s) = ζ (tag s).1 * z s) :
    ∃ E : (Σ x, Fin (e x) × Fin (deg x)) ≃ S,
      ∀ x j k, p (E ⟨x,j,k⟩) = E ⟨x,j+1,k⟩ := by
  classical
  choose a ha using unit
  have orbit (x : C) (k : Fin (deg x)) (t : ℕ) :
      tag ((p ^ t) (a x k)) = ⟨x,k⟩ ∧ z ((p ^ t) (a x k)) = ζ x ^ t := by
    induction t with
    | zero =>
      rw [pow_zero, pow_zero, Equiv.Perm.one_apply]
      exact ha x k
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, fixed, rotate, ih.1, ih.2, pow_succ']
      exact ⟨rfl,rfl⟩
  refine tower_vol24_cycle p e deg a ?_ ?_ ?_ ?_
  · intro x k
    apply unique
    · exact (orbit x k _).1.trans (ha x k).1.symm
    · exact (orbit x k _).2.trans ((primitive x).pow_eq_one.trans (ha x k).2.symm)
  · intro x k t ht lt h
    have one := (orbit x k t).2.symm.trans ((congrArg z h).trans (ha x k).2)
    exact (not_le_of_gt lt) (Nat.le_of_dvd ht (((primitive x).pow_eq_one_iff_dvd t).mp one))
  · intro x k y l i j h
    exact (orbit x k i).1.symm.trans ((congrArg tag h).trans (orbit y l j).1)
  · intro s
    obtain ⟨t, _, ht⟩ := (primitive (tag s).1).eq_pow_of_pow_eq_one (root s)
    refine ⟨(tag s).1, (tag s).2, t, unique _ _ ?_ ?_⟩
    · exact (orbit (tag s).1 (tag s).2 t).1
    · exact (orbit (tag s).1 (tag s).2 t).2.trans ht

#print axioms tower_vol24_roots
end Q473Plus.Cad
