import Mathlib

namespace Q473Plus
open MvPolynomial

theorem atlas_two_points_of_not_maximal {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] (P : Ideal (MvPolynomial σ K)) (hp : P.IsPrime) (hn : ¬ P.IsMaximal) :
    ∃ x ∈ zeroLocus K P, ∃ y ∈ zeroLocus K P, x ≠ y := by
  classical
  letI : P.IsPrime := hp
  have he := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P
  have hne : (zeroLocus K P).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, vanishingIdeal_empty] at he
    exact hp.ne_top he.symm
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  by_contra h
  have hs : zeroLocus K P = {x} := by
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun hy => by
      by_contra hxy
      exact h ⟨y, hy, Ne.symm hxy⟩, fun hy => hy.symm ▸ hx⟩
  rw [hs] at he
  exact hn (isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x, he.symm⟩)

end Q473Plus
