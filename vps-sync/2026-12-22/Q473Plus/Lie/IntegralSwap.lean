import Q473Plus.Effect.BasisGram
import Q473Plus.Effect.UnitTrace
import Q473Plus.Effect.DualCoordinates

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes

theorem integral_swap_of_split
    {N J K : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    [Field K] [CharZero K] {g r : ℕ}
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : M.det ≠ 0)
    (P : Matrix J N K) (Q : Matrix N J K)
    (h1 : Q * P = 1) (h2 : P * Q = 1) (C : Coordinates J)
    (closed : ∀ t ∈ C.units, flipIndex t ∈ C.units)
    (rowExists : ∀ t : C.units, ∃ y, C.block y = t.val.1 ∧ C.row y = t.val.2.1)
    (copies : ∀ u : C.units,
      (Finset.univ.filter fun x => C.block x = u.val.1 ∧ C.row x = u.val.2.2).card =
        C.mult u.val.1)
    (U : Matrix (Fin r) C.units K) (V : Matrix C.units (Fin r) K)
    (hUV : V * U = 1)
    (he : ∀ t, P * (Int.castRingHom K).mapMatrix (e t) =
      (∑ u, U t u • standard C u) * P)
    (mult : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ 2*g)
    (hg : ∀ i j, M i j = (e i * e j).trace) :
    swapPoly (integralTensor e ((Int.castRingHom K).mapMatrix M)⁻¹) (2*g) = 0 := by
  refine transport_zero _ _ (pairMatrix P P) (pairMatrix Q Q) (pairMatrix_inv P Q h1)
    ?_ _ (splitSwap_identity C (2*g) (fun x => ⟨(mult x).1,(mult x).2,
      Nat.cast_ne_zero.mpr (by have := (mult x).1; omega)⟩))
  have hgram : (Int.castRingHom K).mapMatrix M =
      U * (blockGram C closed : Matrix C.units C.units K) * U.transpose := by
    ext i j
    rw [← trace_expansion U (standard C) _ (trace_units C closed rowExists copies) i j,
      ← trace_conjugate P Q h1 h2 _ _ _ _ (he i) (he j), ← map_mul]
    change (M i j : K) = _
    rw [hg]
    simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum]
    rfl
  have hu : IsUnit ((Int.castRingHom K).mapMatrix M).det := by
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    change (M.det : K) ≠ 0
    exact_mod_cast hM
  have hn (t : C.units) : (C.mult t.val.1 : K) ≠ 0 := by
    obtain ⟨y,hy,_⟩ := rowExists t
    rw [← hy]
    exact Nat.cast_ne_zero.mpr (by have := (mult y).1; omega)
  refine split_change C e _ P U V hUV he ?_
  exact dual_representation C P e U V (blockGram C closed) (blockInverse C closed) _
    (by rw [← hgram]; exact Matrix.nonsing_inv_mul _ hu) hUV
    (blockGram_inverse C closed hn) (standardDual_formula C closed) he

end Q473Plus.Effect.Swap
