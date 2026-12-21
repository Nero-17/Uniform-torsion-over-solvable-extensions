import Kummer473BranchAtPrime
import Kummer473MarkedClosed

namespace Q473.Kummer473

theorem branchUniqueAtPoint473 {R : Type} [CommRing R] (M : Ideal R) [M.IsPrime]
    (B : Type) [CommRing B] [Algebra R B] [IsLocalization M.primeCompl B]
    (x : R) (P Q : Ideal R) (hp : P.IsPrime) (hq : Q.IsPrime)
    (hPM : P ≤ M) (hQM : Q ≤ M) (hx : x ∈ P) (hy : x ∈ Q)
    (mp : ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ P → P ≤ J)
    (mq : ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ Q → Q ≤ J)
    (hu : ∃! K : Ideal B, K.IsPrime ∧ algebraMap R B x ∈ K ∧
      ∀ J : Ideal B, J.IsPrime → algebraMap R B x ∈ J → J ≤ K → K ≤ J) :
    P = Q := by
  have heq := hu.unique (branchMinimalAtPrime473 M P hp hPM x hx mp B)
    (branchMinimalAtPrime473 M Q hq hQM x hy mq B)
  exact (branchAtPrime473 M P hp hPM B).2.symm.trans
    ((congrArg (Ideal.comap (algebraMap R B)) heq).trans
      (branchAtPrime473 M Q hq hQM B).2)

theorem markedQuotientClopen473 {R ι : Type} [CommRing R] [Finite ι]
    (x : R) (P : ι → Ideal R) (hi : Function.Injective P)
    (hp : ∀ i, (P i).IsPrime) (hx : ∀ i, x ∈ P i)
    (hmin : ∀ i, ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ P i → P i ≤ J)
    (hcov : ∀ M : PrimeSpectrum R, x ∈ M.asIdeal → ∃ i, P i ≤ M.asIdeal)
    (hu : ∀ M : PrimeSpectrum R, x ∈ M.asIdeal →
      ∃! K : Ideal (Localization.AtPrime M.asIdeal), K.IsPrime ∧
        algebraMap R (Localization.AtPrime M.asIdeal) x ∈ K ∧
        ∀ J : Ideal (Localization.AtPrime M.asIdeal), J.IsPrime →
          algebraMap R (Localization.AtPrime M.asIdeal) x ∈ J → J ≤ K → K ≤ J)
    (p : ι → Prop) :
    IsClopen (⋃ i : {i // p i}, PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {x})) ⁻¹'
      PrimeSpectrum.zeroLocus (P i.val : Set R)) := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have hm (z : PrimeSpectrum (R ⧸ Ideal.span {x})) :
      x ∈ (PrimeSpectrum.comap q z).asIdeal := by
    change q x ∈ z.asIdeal
    have hz : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton x))
    rw [hz]
    exact z.asIdeal.zero_mem
  refine markedClosedBranches473 (fun i => PrimeSpectrum.comap q ⁻¹'
    PrimeSpectrum.zeroLocus (P i : Set R)) ?_ ?_ ?_ p
  · intro i
    exact (PrimeSpectrum.isClosed_zeroLocus _).preimage (PrimeSpectrum.continuous_comap q)
  · intro z
    exact hcov (PrimeSpectrum.comap q z) (hm z)
  · intro z i j hzi hzj
    apply hi
    exact branchUniqueAtPoint473 (PrimeSpectrum.comap q z).asIdeal
      (Localization.AtPrime (PrimeSpectrum.comap q z).asIdeal)
      x (P i) (P j) (hp i) (hp j) hzi hzj (hx i) (hx j) (hmin i) (hmin j)
      (hu _ (hm z))

end Q473.Kummer473
