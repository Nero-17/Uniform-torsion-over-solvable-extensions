import Mathlib

namespace Q473.Regular1169
open PrimeSpectrum

variable {R : Type*} [CommRing R]

private theorem zeroOpen (a : R) :
    IsOpen {p : PrimeSpectrum R | algebraMap R (Localization.AtPrime p.asIdeal) a = 0} := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨d, hd⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) a).mp hp
  refine ⟨(basicOpen (d : R) : Set (PrimeSpectrum R)), ?_, (basicOpen _).isOpen,
    (mem_basicOpen _ p).mpr d.property⟩
  intro q hq
  exact (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal) a).mpr ⟨⟨d.val, (mem_basicOpen _ q).mp hq⟩, hd⟩

private theorem regular_iff (x : R) (p : PrimeSpectrum R) :
    Function.Injective (fun z : Localization.AtPrime p.asIdeal =>
      algebraMap R (Localization.AtPrime p.asIdeal) x * z) ↔
    LinearMap.ker (LinearMap.mul R R x) ≤
      LinearMap.ker (Algebra.linearMap R (Localization.AtPrime p.asIdeal)) := by
  let S := Localization.AtPrime p.asIdeal
  let f := algebraMap R S
  constructor
  · intro h a ha
    change x * a = 0 at ha
    change f a = 0
    apply h
    change f x * f a = f x * 0
    rw [← map_mul, ha, map_zero, mul_zero]
  · intro h
    have cancel : ∀ z : S, f x * z = 0 → z = 0 := by
      intro z hz
      obtain ⟨⟨a, d⟩, he⟩ := IsLocalization.surj p.asIdeal.primeCompl z
      change z * f d.val = f a at he
      have hxa : f (x * a) = 0 := by
        rw [map_mul, ← he, ← mul_assoc, hz, zero_mul]
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl S (x * a)).mp hxa
      have hat : t.val * a ∈ LinearMap.ker (LinearMap.mul R R x) := by
        change x * (t.val * a) = 0
        rw [mul_left_comm, ht]
      have hta : f (t.val * a) = 0 := h hat
      rw [map_mul] at hta
      have ha : f a = 0 := (IsUnit.mul_right_eq_zero (IsLocalization.map_units S t)).mp hta
      exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units S d)).mp (he.trans ha)
    intro u v huv
    change f x * u = f x * v at huv
    exact sub_eq_zero.mp (cancel (u - v) (by rw [mul_sub, huv, sub_self]))

theorem regular_open [IsNoetherianRing R] (x : R) :
    IsOpen {p : PrimeSpectrum R | Function.Injective
      (fun z : Localization.AtPrime p.asIdeal =>
        algebraMap R (Localization.AtPrime p.asIdeal) x * z)} := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker (LinearMap.mul R R x))
  have heq : {p : PrimeSpectrum R | Function.Injective
      (fun z : Localization.AtPrime p.asIdeal =>
        algebraMap R (Localization.AtPrime p.asIdeal) x * z)} =
      ⋂ a ∈ s, {p : PrimeSpectrum R | algebraMap R (Localization.AtPrime p.asIdeal) a = 0} := by
    ext p
    simp only [Set.mem_setOf_eq, regular_iff, ← hs, Submodule.span_le, Set.mem_iInter]
    constructor
    · intro h a ha
      exact h ha
    · intro h a ha
      exact h a ha
  rw [heq]
  exact isOpen_biInter_finset fun a _ => zeroOpen a

#print axioms regular_open
end Q473.Regular1169
