import Mathlib

namespace Q473Plus.Effect.Degree

theorem smooth_lift_criterion {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.FG) :
    Algebra.Smooth K (MvPolynomial (Fin n) K ⧸ I) ↔
      ∃ s : (MvPolynomial (Fin n) K ⧸ I) →ₐ[K] (MvPolynomial (Fin n) K ⧸ I ^ 2),
        (Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide : 2 ≠ 0))).comp s =
          AlgHom.id K _ := by
  let f := Ideal.Quotient.mkₐ K I
  have aux (J : Ideal (MvPolynomial (Fin n) K) ) (le : J ≤ I)
      (g : (MvPolynomial (Fin n) K ⧸ J) →ₐ[K] (MvPolynomial (Fin n) K ⧸ I))
      (hg : ∀ x, g (Ideal.Quotient.mk J x) = f x) :
      g = Ideal.Quotient.factorₐ K le := by
    apply AlgHom.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hg x
  have le : RingHom.ker f.toRingHom ^ 2 ≤ I := by
    rw [show RingHom.ker f.toRingHom = I from Ideal.Quotient.mkₐ_ker K I]
    exact Ideal.pow_le_self (by decide)
  have e := Algebra.FormallySmooth.iff_split_surjection f (Ideal.Quotient.mkₐ_surjective K I)
  rw [aux _ le _ f.kerSquareLift_mk] at e
  revert le e
  rw [show RingHom.ker f.toRingHom = I from Ideal.Quotient.mkₐ_ker K I]
  intro le e
  exact ⟨fun h => e.mp h.formallySmooth, fun h =>
    ⟨e.mpr h, Algebra.FinitePresentation.quotient hI⟩⟩

end Q473Plus.Effect.Degree
