import Kummer473LocalizedMinimal
import KummerMarkedPrime2548

namespace Q473.Kummer473
open Polynomial

theorem localizedMarkedBranch2548 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e)
    (mark : D ⧸ Ideal.span ({x} : Set D)) (hid : mark * mark = mark) :
    ∃ E : D, Ideal.Quotient.mk (Ideal.span {x}) E = mark ∧
      ∃! P : Ideal D, (P.IsPrime ∧ x ∈ P ∧
        ∀ J : Ideal D, J.IsPrime → x ∈ J → J ≤ P → P ≤ J) ∧
        ∀ [hP : P.IsPrime],
          ∃ a : Localization.AtPrime P,
            Ideal.map (algebraMap D (Localization.AtPrime P))
              (Ideal.span {x} ⊔ Ideal.span {1 - E}) = Ideal.span {a} ∧
            Function.Injective (fun z => a * z) ∧
            (E ∉ P → a = algebraMap D (Localization.AtPrime P) x) := by
  have ht : algebraMap A[X] B X ≠ 0 := by
    intro h
    obtain ⟨m, hmX⟩ := (IsLocalization.map_eq_zero_iff M B X).mp h
    have hm0 : (m : A[X]) ≠ 0 := by
      intro hz
      exact hm m (by rw [hz, map_zero])
    exact (mul_ne_zero hm0 Polynomial.X_ne_zero) hmX
  have hne : x ≠ 0 := by
    intro h
    exact pow_ne_zero e ht (hx.symm.trans (by rw [h] <;> rfl))
  obtain ⟨E, hE, hloc⟩ := markedPrime2548 x hne mark hid
  obtain ⟨P, hp, huniq⟩ := (localizedCoordinateMinimal473 M hm D σ hD x e he hx).2
  refine ⟨E, hE, P, ⟨hp, ?_⟩, fun Q hQ => huniq Q hQ.1⟩
  intro hP
  exact @hloc P hP

end Q473.Kummer473
