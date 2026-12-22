import Q473Plus.Lie.IntegralFrame
import Q473Plus.Lie.IntegralSwap
import Q473Plus.Lie.TraceSplit
namespace Q473Plus.Lie.Grid.Model
open Matrix Primes Nearby Q473Plus.Effect.Swap
variable {p D g d : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F]
  [Algebra.IsAlgebraic ℚ_[p] F] {J : Type} [Fintype J] [DecidableEq J] {s : J → ℕ}

set_option maxHeartbeats 1600000 in
theorem basis_frame {r : ℕ} [CharZero F] (S : Set (Mat d p))
    (z : ∀ i, Fin (s i))
    (w : Fin r ≃ (Σ i, Fin (s i) × Fin (s i)))
    (M : Matrix (Fin r) (Fin r) ℤ)
    (hm : M.det ≠ 0) (hd : M.det.natAbs ≤ D)
    (e : (Fin r) → Matrix (Fin d) (Fin d) ℤ)
    (one : ∃ c : (Fin r) → ℤ, (1 : Matrix (Fin d) (Fin d) ℤ) = ∑ t, c t • e t)
    (mul : ∀ i j, ∃ c : (Fin r) → ℤ, e i * e j = ∑ t, c t • e t)
    (hg : ∀ i j, M i j = Matrix.trace (e i * e j))
    (E : Subalgebra F (Matrix (Fin d) (Fin d) F)) (f : E ≃ₐ[F] Components s F)
    (he : ∀ t, (Int.castRingHom F).mapMatrix (e t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : (Fin r) → F, a = ∑ t, c t • (Int.castRingHom F).mapMatrix (e t))
    (poly : swapPoly (integralTensor e ((Int.castRingHom F).mapMatrix M)⁻¹) (2*g) = 0)
    (mem : ∀ t : S, t.val.map ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) ∈ E)
    (L : IntermediateField ℚ_[p] F) (O : LocalIntegers p L) :
    Nonempty (SplitFrame O S (Nat.log p D)) := by
  refine integral_frame S z (M.reindex w w) ?_ ?_ (e ∘ w.symm) ?_ ?_ ?_ E f
    (fun t => he (w.symm t)) ?_ _ ?_ poly mem L O
  · rwa [Matrix.det_reindex_self]
  · rwa [Matrix.det_reindex_self]
  · obtain ⟨c,hc⟩ := one
    exact ⟨c ∘ w.symm,hc.trans (Equiv.sum_comp w.symm (fun t => c t • e t)).symm⟩
  · intro i j
    obtain ⟨c,hc⟩ := mul (w.symm i) (w.symm j)
    exact ⟨c ∘ w.symm,hc.trans (Equiv.sum_comp w.symm (fun t => c t • e t)).symm⟩
  · exact fun i j => hg (w.symm i) (w.symm j)
  · intro a ha
    obtain ⟨c,hc⟩ := hspan a ha
    exact ⟨c ∘ w.symm,hc.trans (Equiv.sum_comp w.symm
      (fun t => c t • (Int.castRingHom F).mapMatrix (e t))).symm⟩
  · intro i j a b
    have eq : (Int.castRingHom F).mapMatrix (M.reindex w w) =
        ((Int.castRingHom F).mapMatrix M).reindex w w := rfl
    rw [eq,Matrix.inv_reindex]
    change (∑ t, (e t i a : F) * ∑ k, (((Int.castRingHom F).mapMatrix M)⁻¹ t k) *
      (e k j b : F)) = _
    rw [← Equiv.sum_comp w.symm]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    exact (Equiv.sum_comp w.symm (fun k => (((Int.castRingHom F).mapMatrix M)⁻¹
      (w.symm t) k) * (e k j b : F))).symm
end Q473Plus.Lie.Grid.Model
