import Mathlib

namespace Q473Plus
open MvPolynomial

theorem atlasDimensionPoints {L : Type} [Field L] {b m : ℕ}
    (H : Fin m → MvPolynomial (Fin b) L) (x y : Fin b → L)
    (hx : ∀ j, aeval x (H j) = 0) (hy : ∀ j, aeval y (H j) = 0)
    (hne : ∃ i, x i ≠ y i) :
    ∃ f g : (MvPolynomial (Fin b) L ⧸ Ideal.span (Set.range H)) →ₐ[L] L, f ≠ g := by
  let I := Ideal.span (Set.range H)
  have kills (z : Fin b → L) (hz : ∀ j, aeval z (H j) = 0) :
      ∀ p ∈ I, aeval z p = 0 := by
    have h : I ≤ RingHom.ker (aeval z : MvPolynomial (Fin b) L →ₐ[L] L) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hz j
    exact fun p hp => h hp
  refine ⟨Ideal.Quotient.liftₐ I (aeval x) (kills x hx),
    Ideal.Quotient.liftₐ I (aeval y) (kills y hy), ?_⟩
  obtain ⟨i, hi⟩ := hne
  intro he
  apply hi
  have e := DFunLike.congr_fun he (Ideal.Quotient.mk I (X i))
  change aeval x (X i : MvPolynomial (Fin b) L) = aeval y (X i : MvPolynomial (Fin b) L) at e
  simpa using e

end Q473Plus
