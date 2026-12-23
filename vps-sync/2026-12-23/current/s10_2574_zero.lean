import Mathlib

namespace Q473.Artin2574

open Module IsLocalRing
open scoped ENat

variable (K A M : Type*) [Field K] [CommRing A] [Algebra K A]
  [Module.Finite K A] [AddCommGroup M] [Module A M] [Module K M]
  [IsScalarTower K A M] [Module.Invertible A M]

/-- Finite affine model: A is the coordinate algebra, M the invertible
module of sections. No nontriviality condition is imposed on A. -/
theorem zeroTwistEquiv : Nonempty (M ≃ₗ[K] A) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  have h : CommRing.Pic.mk A M = 1 := Subsingleton.elim _ _
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_one_iff.mp h
  exact ⟨e.restrictScalars K⟩

theorem zeroTwistLength :
    finrank K M = finrank K A ∧
    (finrank K M : ℕ∞) = Module.length K A ∧
    Module.length K M = Module.length K A := by
  obtain ⟨e⟩ := zeroTwistEquiv K A M
  exact ⟨e.finrank_eq, by rw [e.finrank_eq, Module.length_eq_finrank], e.length_eq⟩

theorem zeroTwistEmpty [Subsingleton A] : finrank K M = 0 := by
  rw [(zeroTwistLength K A M).1]
  exact finrank_zero_of_subsingleton

/-- On a local factor one must retain the degree of the residue extension.
The left side counts sections over the base field, not over the local ring. -/
theorem zeroTwistLocal [IsLocalRing A] :
    (finrank K M : ℕ∞) =
      Module.length A A * Module.length (ResidueField K) (ResidueField A) := by
  rw [(zeroTwistLength K A M).2.1]
  exact IsLocalRing.length_restrictScalars K A A

end Q473.Artin2574
