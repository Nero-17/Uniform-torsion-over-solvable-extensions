import s05_divide_conditional
import s05_divide_gram_transport
import s05_divide_ker_regular

namespace Q473.S05Divide

open Q473.CE74.GramTransport Q473.S05.DivideKerRegular

attribute [local instance high] Submodule.module Prod.instModule

theorem integral_det {L I J : Type*} [AddCommGroup L]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : LinearMap.BilinForm ℤ L) (hB : B.SeparatingLeft)
    (p : L →ₗ[ℤ] L) (hp : ∀ x, p (p x) = p x)
    (hs : ∀ x y, B (p x) y = B x (p y))
    (u : Module.Basis I ℤ L) (a : Module.Basis J ℤ (LinearMap.range p)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℤ (LinearMap.ker p)),
      (LinearMap.BilinForm.toMatrix b (LinearMap.BilinForm.restrict B (LinearMap.ker p))).det ≠ 0 ∧
      |(gram B (fun j => (a j).val)).det| ≠ 0 ∧
      |(gram B (fun j => (a j).val)).det| ∣ |(gram B u).det| ∧
      |(gram B (fun j => (a j).val)).det| ≤ |(gram B u).det| := by
  letI : Module.Free ℤ L := Module.Free.of_basis u
  letI : Module.Finite ℤ L := Module.Finite.of_basis u
  let b := Module.finBasis ℤ (LinearMap.ker p)
  refine ⟨_, b, ker_gram_det_ne_zero B hB p hp hs b, ?_⟩
  let c := (a.prod b).map (split p hp)
  let T := gram B (fun j => (a j).val)
  have hu : (gram B u).det ≠ 0 := by
    have he : gram B u = LinearMap.BilinForm.toMatrix u B := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [he, ← Matrix.separatingLeft_iff_det_ne_zero,
      LinearMap.BilinForm.separatingLeft_toMatrix_iff]
    exact hB
  have ht := gram_abs_eq B c u
  have hc : (gram B c).det ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at ht
    exact hu (abs_eq_zero.mp ht.symm)
  have hsplit : T.det ∣ (gram B c).det ∧
      ((gram B c).det ≠ 0 → |T.det| ≤ |(gram B c).det|) :=
    divide p hp B hs a b T (fun _ _ => rfl)
  exact ⟨fun h => ne_zero_of_dvd_ne_zero hc hsplit.1 (abs_eq_zero.mp h),
    by rw [← ht]; exact (abs_dvd_abs _ _).mpr hsplit.1, (hsplit.2 hc).trans_eq ht⟩

end Q473.S05Divide
