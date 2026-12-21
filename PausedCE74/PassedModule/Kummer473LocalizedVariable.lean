import Mathlib

namespace Q473.Kummer473
open Polynomial

theorem variablePrime473 {A : Type} [CommRing A] [IsDomain A] :
    (Ideal.span {(X : A[X])}).IsPrime := by
  have he : Ideal.span {(X : A[X])} = RingHom.ker (constantCoeff : A[X] →+* A) := by
    ext p
    rw [Ideal.mem_span_singleton, X_dvd_iff, RingHom.mem_ker]
    rfl
  rw [he]
  constructor
  · intro h
    have ho : (1 : A[X]) ∈ RingHom.ker (constantCoeff : A[X] →+* A) := by
      rw [h]; trivial
    exact one_ne_zero ((map_one (constantCoeff : A[X] →+* A)).symm.trans (RingHom.mem_ker.mp ho))
  · intro a b hab
    rw [RingHom.mem_ker, map_mul] at hab
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact mul_eq_zero.mp hab

theorem localizedVariable473 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    (B : Type) [CommRing B] [Algebra A[X] B] [IsLocalization M B] :
    (Ideal.span {algebraMap A[X] B X}).IsPrime ∧
    (Ideal.span {algebraMap A[X] B X}).comap (algebraMap A[X] B) =
      Ideal.span {(X : A[X])} ∧
    ∃ g : (B ⧸ Ideal.span {algebraMap A[X] B X}) →+* FractionRing A,
      Function.Injective g ∧ ∀ p : A[X],
      g (Ideal.Quotient.mk _ (algebraMap A[X] B p)) =
        algebraMap A (FractionRing A) (constantCoeff p) := by
  let f := (algebraMap A (FractionRing A)).comp (constantCoeff : A[X] →+* A)
  have hi := IsFractionRing.injective A (FractionRing A)
  have hu : ∀ m : M, IsUnit (f m) := by
    intro m
    apply isUnit_iff_ne_zero.mpr
    change algebraMap A (FractionRing A) (constantCoeff (m : A[X])) ≠ 0
    exact fun h => hm m (hi (h.trans (map_zero _).symm))
  let l : B →+* FractionRing A := IsLocalization.lift hu
  have hl (p : A[X]) : l (algebraMap A[X] B p) = f p := by
    exact IsLocalization.lift_eq hu p
  have hz (p : A[X]) : l (algebraMap A[X] B p) = 0 ↔ X ∣ p := by
    rw [hl, X_dvd_iff]
    change algebraMap A (FractionRing A) (constantCoeff p) = 0 ↔ constantCoeff p = 0
    exact ⟨fun h => hi (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have hk : Ideal.span {algebraMap A[X] B X} = RingHom.ker l := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟩
      exact (hz X).mpr dvd_rfl
    · intro b hb
      obtain ⟨⟨p, m⟩, he⟩ := IsLocalization.surj M b
      change b * algebraMap A[X] B (m : A[X]) = algebraMap A[X] B p at he
      have hp : X ∣ p := (hz p).mp (by rw [← he, map_mul, RingHom.mem_ker.mp hb, zero_mul])
      obtain ⟨w, hw⟩ := hp
      rw [hw, map_mul] at he
      obtain ⟨u, eu⟩ := IsLocalization.map_units B m
      rw [← eu] at he
      apply Ideal.mem_span_singleton.mpr
      refine ⟨algebraMap A[X] B w * ↑u⁻¹, ?_⟩
      rw [← mul_assoc, ← he, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk]
    constructor
    · intro h
      have ho : (1 : B) ∈ RingHom.ker l := by rw [h]; trivial
      exact one_ne_zero ((map_one l).symm.trans (RingHom.mem_ker.mp ho))
    · intro a b hab
      rw [RingHom.mem_ker, map_mul] at hab
      rw [RingHom.mem_ker, RingHom.mem_ker]
      exact mul_eq_zero.mp hab
  · ext p
    rw [hk, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_span_singleton]
    exact hz p
  · rw [hk]
    exact ⟨RingHom.kerLift l, RingHom.kerLift_injective l, fun p => hl p⟩

end Q473.Kummer473