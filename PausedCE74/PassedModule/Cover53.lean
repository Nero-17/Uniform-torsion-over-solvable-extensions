import Q473Plus.Effect.CoordinateAlgebra
import Mathlib
open Q473Plus.Effect.Payload MvPolynomial
namespace Cartier473
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type} [Fintype I]
theorem degree_zero_int53 (a : grading I 0) : ∃ n : ℤ, a = (n : grading I 0) := by
  refine ⟨a.val.coeff 0, ?_⟩
  apply Subtype.ext
  have h : IsHomogeneous a.val 0 := a.property
  have cast_val : ∀ n : ℤ, ((n : grading I 0)).val = C n := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [Int.cast_zero, map_zero]; rfl
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, map_add, map_one]
      change ((↑(n : ℤ) : grading I 0)).val + 1 = _
      rw [ih]
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, map_sub, map_one]
      change ((↑(-(n : ℤ)) : grading I 0)).val - 1 = _
      rw [ih]
  rw [cast_val]
  classical
  apply MvPolynomial.ext
  intro d
  change a.val.coeff d = (MvPolynomial.monomial 0 (a.val.coeff 0)).coeff d
  rw [MvPolynomial.coeff_monomial]
  by_cases hd : d = 0
  · subst d
    simp
  · have hz : a.val.coeff d = 0 := by
      by_contra hn
      have he := h hn
      apply hd
      ext i
      by_cases hi : i ∈ d.support
      · have hle : d i ≤ ∑ j ∈ d.support, d j :=
          Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi
        have hsum : (∑ j ∈ d.support, d j) = 0 := by
          change d.sum (fun _ n => n • (1 : ℕ)) = 0 at he
          simpa [Finsupp.sum] using he
        exact Nat.eq_zero_of_le_zero (hle.trans_eq hsum)
      · exact not_ne_iff.mp (fun hne => hi (Finsupp.mem_support_iff.mpr hne))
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
