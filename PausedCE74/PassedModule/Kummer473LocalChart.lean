import Kummer473LocalizedMinimal

namespace Q473.Kummer473
open Polynomial

theorem minimalAcrossChart473 {D R : Type} [CommRing D] [CommRing R]
    (e : D ≃+* R) (x : D) (P : Ideal D)
    (hp : P.IsPrime ∧ x ∈ P ∧
      ∀ J : Ideal D, J.IsPrime → x ∈ J → J ≤ P → P ≤ J) :
    (P.comap e.symm.toRingHom).IsPrime ∧ e x ∈ P.comap e.symm.toRingHom ∧
      ∀ J : Ideal R, J.IsPrime → e x ∈ J → J ≤ P.comap e.symm.toRingHom →
        P.comap e.symm.toRingHom ≤ J := by
  refine ⟨hp.1.comap e.symm.toRingHom, ?_, ?_⟩
  · change e.symm (e x) ∈ P
    rw [e.symm_apply_apply]
    exact hp.2.1
  · intro J hj hx hle
    have h : J.comap e.toRingHom ≤ P := by
      intro a ha
      have ht := hle (show e a ∈ J from ha)
      change e.symm (e a) ∈ P at ht
      rwa [e.symm_apply_apply] at ht
    have k := hp.2.2 _ (hj.comap e.toRingHom) hx h
    intro b hb
    have ht : e.symm b ∈ J.comap e.toRingHom := k hb
    change e (e.symm b) ∈ J at ht
    rwa [e.apply_symm_apply] at ht

theorem uniqueAcrossChart473 {D R : Type} [CommRing D] [CommRing R]
    (e : D ≃+* R) (x : D)
    (hu : ∃! P : Ideal D, P.IsPrime ∧ x ∈ P ∧
      ∀ J : Ideal D, J.IsPrime → x ∈ J → J ≤ P → P ≤ J) :
    ∃! Q : Ideal R, Q.IsPrime ∧ e x ∈ Q ∧
      ∀ J : Ideal R, J.IsPrime → e x ∈ J → J ≤ Q → Q ≤ J := by
  obtain ⟨P, hp, huniq⟩ := hu
  refine ⟨_, minimalAcrossChart473 e x P hp, ?_⟩
  intro Q hq
  have h := minimalAcrossChart473 e.symm (e x) Q hq
  rw [e.symm_apply_apply] at h
  have he : Q.comap e.toRingHom = P := huniq _ h
  rw [← he]
  ext b
  change b ∈ Q ↔ e (e.symm b) ∈ Q
  rw [e.apply_symm_apply]

theorem localKummerChart473 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e)
    {R : Type} [CommRing R] (chart : D ≃+* R) (y : R) (hy : chart x = y) :
    ∃! Q : Ideal R, Q.IsPrime ∧ y ∈ Q ∧
      ∀ J : Ideal R, J.IsPrime → y ∈ J → J ≤ Q → Q ≤ J := by
  subst y
  exact uniqueAcrossChart473 chart x
    (localizedCoordinateMinimal473 M hm D σ hD x e he hx).2

end Q473.Kummer473
