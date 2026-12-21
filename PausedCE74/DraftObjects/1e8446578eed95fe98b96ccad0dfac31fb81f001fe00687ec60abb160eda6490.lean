import Q473Plus.Effect.CoordinateAlgebra
import Mathlib
open Q473Plus.Effect.Payload MvPolynomial
namespace Cartier473
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type} [Fintype I]
theorem degree_zero_int53 (a : grading I 0) : ∃ n : ℤ, a = (n : grading I 0) := by
  refine ⟨coeff 0 a.val, ?_⟩
  apply Subtype.ext
  have h : IsHomogeneous a.val 0 := a.property
  have hc : ((↑(coeff 0 a.val) : grading I 0)).val = C (coeff 0 a.val) := by simp
  rw [hc]
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · have hz : coeff d a.val = 0 := by
      by_contra hn
      exact hd (Finsupp.degree_eq_zero_iff.mp (h d (mem_support_iff.mpr hn)))
    simp [hz, hd, Ne.symm hd]
theorem away_surjective53 (j : I) : Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom (awayChart j)) (fun k : I => awayRatio k j)) := by
  let r := MvPolynomial.eval₂Hom (Int.castRingHom (awayChart j)) (fun k : I => awayRatio k j)
  intro b
  change ∃ p, r p = b
  have hb : b ∈ Algebra.adjoin (grading I 0) (Set.range (fun k => awayRatio k j)) := by
    rw [coordinate_adjoin]
    trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨X k, by simp [r]⟩
  | algebraMap a =>
      obtain ⟨n, rfl⟩ := degree_zero_int53 a
      exact ⟨C n, by simp [r]⟩
  | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
  | mul x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p * q, by rw [map_mul, hp, hq]⟩
end Cartier473
