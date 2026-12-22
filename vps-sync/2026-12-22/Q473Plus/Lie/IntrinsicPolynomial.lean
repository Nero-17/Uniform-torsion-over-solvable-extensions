import Q473Plus.Lie.DirectReduction
import Q473Plus.Lie.SwapTransfer
namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes Q473.Rank Matrix
theorem intrinsic_integral_poly {N : Type} [Fintype N] [DecidableEq N]
    {r g : ℕ} (hcard : Fintype.card N = 2*g)
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ) (hM : M.det ≠ 0)
    (exclude : ∀ y : Fin r → ℂ, ¬ hasRankOne (linComb e y))
    (hunit : ∃ c : Fin r → ℤ, (1 : Matrix N N ℤ) = ∑ t, c t • e t)
    (hmul : ∀ i j, ∃ c : Fin r → ℤ, e i * e j = ∑ t, c t • e t)
    (hg : ∀ i j, M i j = (e i * e j).trace)
    (K : Type) [Field K] [CharZero K] :
    swapPoly (integralTensor e ((Int.castRingHom K).mapMatrix M)⁻¹) (2*g) = 0 := by
  apply swap_transfer (K := ℂ) e M hM
  · have hu : IsUnit ((Int.castRingHom ℂ).mapMatrix M).det := by
      rw [← RingHom.map_det, isUnit_iff_ne_zero]
      change (M.det : ℂ) ≠ 0
      exact_mod_cast hM
    obtain ⟨F,hf,hgen,_⟩ := reduced_order ℂ e e hunit hmul
      (fun t => ⟨fun s => if s = t then 1 else 0,by simp⟩)
    have hgram (i j : Fin r) : ((Int.castRingHom ℂ).mapMatrix M) i j =
        ((Int.castRingHom ℂ).mapMatrix (e i) * (Int.castRingHom ℂ).mapMatrix (e j)).trace := by
      rw [← map_mul]
      change (M i j : ℂ) = _
      rw [hg]
      simp only [Matrix.trace, Matrix.diag_apply,Int.cast_sum]
      rfl
    have hbases := traceBases_of_inverse F _ hf hgen _ _ hgram
      (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)
    have hex (X : Matrix N N ℂ) (hx : X ∈ F) : ¬ Q473.Rank.hasRankOne X := by
      obtain ⟨c,rfl⟩ := hgen X hx
      have eq : Q473.Rank.linComb e c = ∑ t, c t • (Int.castRingHom ℂ).mapMatrix (e t) := by
        ext i j
        simp only [Q473.Rank.linComb_apply, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
        rfl
      rw [← eq]
      exact exclude c
    have hz := intrinsic_swap hbases hex
    rw [hcard] at hz
    convert hz using 2
    ext ⟨i,j⟩ ⟨a,b⟩
    simp only [casimir,integralTensor,pairMatrix, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rfl


theorem map_linComb_mem {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    {r : ℕ} (e : Fin r → Matrix N N ℤ)
    {F : Type} [Field F] [Algebra ℚ_[p] F] (E : Subalgebra F (Matrix N N F))
    (h : ∀ y : Fin r → F, linComb e y ∈ E)
    (t : Set.range (linComb e : (Fin r → ℤ_[p]) → Matrix N N ℤ_[p])) :
    t.val.map ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) ∈ E := by
  obtain ⟨_,y,rfl⟩ := t
  let j := (algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])
  convert h (j ∘ y) using 1
  ext i a
  simp only [Matrix.map_apply,linComb_apply,map_sum,map_mul,map_intCast,Function.comp_apply]
  rfl
end Q473Plus.Effect.Swap
