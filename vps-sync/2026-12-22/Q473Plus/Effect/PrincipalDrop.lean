import Q473Plus.Effect.NormalizeCoordinates
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
open Algebra
theorem principal_generic_drop (A K S : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing S] [IsDomain S] [Algebra A S] [Algebra.FiniteType A S]
    (inj : Function.Injective (algebraMap A S)) (s : S) (hs : s ≠ 0) :
    ringKrullDim ((S ⧸ Ideal.span {s}) ⊗[A] K) < ringKrullDim (S ⊗[A] K) := by
  have le : Algebra.algebraMapSubmonoid S (nonZeroDivisors A) ≤ nonZeroDivisors S := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hx))
  have dom : IsDomain (S ⊗[A] K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ le
  have sn : algebraMap S (S ⊗[A] K) s ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _ le)).mpr hs
  have dim : ∃ d : ℕ, ringKrullDim (S ⊗[A] K) = d := by
    have nd := (Algebra.TensorProduct.comm A S K).toRingEquiv.symm
    have nt : Nontrivial (K ⊗[A] S) := nd.symm.injective.nontrivial
    obtain ⟨d,_,hd,_⟩ := normalize_coordinates K (K ⊗[A] S)
    exact ⟨d,(ringKrullDim_eq_of_ringEquiv nd.symm).trans hd⟩
  rw [ringKrullDim_eq_of_ringEquiv
    (Algebra.TensorProduct.quotientTensorEquiv (R := A) A K S (Ideal.span {s})).toRingEquiv,
    Ideal.map_span,Set.image_singleton]
  have bound := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero sn)
  by_contra! h
  obtain ⟨d,hd⟩ := dim
  have bad := (add_le_add_left h 1).trans bound
  rw [hd] at bad
  exact (Nat.not_succ_le_self d) (by exact_mod_cast bad)
#print axioms principal_generic_drop
end Q473Plus.Effect.RelativeConstants
