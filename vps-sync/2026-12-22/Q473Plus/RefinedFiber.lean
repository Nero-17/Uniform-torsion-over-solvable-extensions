import Q473Plus.RegularRefinement
import Q473Plus.Cad.InvariantOrbit

open PrimeSpectrum
namespace Q473Plus
open Cad
variable {G J : Type} [Group G] {R : J → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
  {σ : ∀ i, G →* (R i ≃ₐ[ℚ] R i)} {c : ∀ i, G → R i}
  (D : RegularRefinement R σ c) (coord : ∀ i u x, σ i u (c i x) = c i (x*u⁻¹))
  {L : Type} [Field L] [Algebra ℚ L]
include coord

theorem RegularRefinement.free (j : D.Index) (y : D.ring j →ₐ[ℚ] L)
    (g : G) (h : ∀ r, y (D.action j g r) = y r) : g = 1 := by
  let a := y.toRingHom.comp (algebraMap (R j.1) (D.ring j))
  let p : PrimeSpectrum (R j.1) := ⟨RingHom.ker a, RingHom.ker_isPrime _⟩
  have hp : p ∈ basicOpen (D.f j.1 j.2) := by
    rw [mem_basicOpen]
    change y (algebraMap (R j.1) (D.ring j) (D.f j.1 j.2)) ≠ 0
    exact ((show IsUnit (algebraMap (R j.1) (D.ring j) (D.f j.1 j.2)) from IsLocalization.Away.algebraMap_isUnit _).map y).ne_zero
  refine regularOpen_free (σ j.1) (c j.1) (coord j.1) a p rfl (D.sub j.1 j.2 hp) g ?_
  intro r
  change y (algebraMap (R j.1) (D.ring j) (σ j.1 g r)) = _
  rw [← localizationAction_apply _ _ (D.inv j.1 j.2) g r]
  exact h _

theorem RegularRefinement.fiber [Finite G] (j : D.Index) (y z : D.ring j →ₐ[ℚ] L)
    (h : ∀ r : invariantAlgebra (D.action j), y r.val = z r.val) :
    ∃! u : G, ∀ r, y (D.action j u r) = z r := by
  obtain ⟨u,hu⟩ := invariant_orbit (D.action j) y z h
  refine ⟨u,hu,?_⟩
  intro v hv
  apply mul_inv_eq_one.mp
  apply D.free coord j y
  intro r
  rw [map_mul]
  change y (D.action j v (D.action j u⁻¹ r)) = y r
  rw [hv,← hu]
  change y ((D.action j u * D.action j u⁻¹) r) = y r
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

end Q473Plus


