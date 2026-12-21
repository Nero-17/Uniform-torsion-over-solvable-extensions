import Mathlib

namespace Cartier473

theorem colon_eval_regular90 {k σ S : Type*} [CommRing k] [CommRing S]
    (c : k →+* S) (x : σ → S) (L : MvPolynomial σ k)
    (surj : Function.Surjective (MvPolynomial.eval₂Hom c x))
    (sat : ∀ F : MvPolynomial σ k,
      L * F ∈ RingHom.ker (MvPolynomial.eval₂Hom c x) →
      F ∈ RingHom.ker (MvPolynomial.eval₂Hom c x)) (N : ℕ) :
    Function.Injective (fun z : S => MvPolynomial.eval₂Hom c x L ^ (2 * N) * z) := by
  have cancel : ∀ z : S, MvPolynomial.eval₂Hom c x L * z = 0 → z = 0 := by
    intro z hz
    obtain ⟨F, rfl⟩ := surj z
    apply sat F
    change MvPolynomial.eval₂Hom c x (L * F) = 0
    rw [map_mul, hz]
  have powers : ∀ m : ℕ, ∀ z : S, MvPolynomial.eval₂Hom c x L ^ m * z = 0 → z = 0 := by
    intro m
    induction m with
    | zero =>
      intro z hz
      simpa using hz
    | succ m ih =>
      intro z hz
      apply ih
      apply cancel
      rwa [pow_succ', mul_assoc] at hz
  intro a b e
  apply sub_eq_zero.mp
  apply powers (2 * N)
  rw [mul_sub]
  exact sub_eq_zero.mpr e

end Cartier473
