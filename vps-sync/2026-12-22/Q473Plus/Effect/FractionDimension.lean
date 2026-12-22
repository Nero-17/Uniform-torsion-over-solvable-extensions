import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct nonZeroDivisors
open Order
variable (A B K T D C : Type) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing T] [IsDomain T] [Algebra A T]
    [CommRing D] [Algebra T D] [Field C] [Algebra T C] [IsFractionRing T C]

private theorem generic_dim_of_comap (f : B →+* D)
    (mono : StrictMono (PrimeSpectrum.comap f))
    (inj : Function.Injective (algebraMap A T))
    (comm : ∀ x : A, f (algebraMap A B x) = algebraMap T D (algebraMap A T x)) :
    ringKrullDim (D ⊗[T] C) ≤ ringKrullDim (B ⊗[A] K) := by
  let M := Algebra.algebraMapSubmonoid B A⁰
  let N := Algebra.algebraMapSubmonoid D T⁰
  let e := IsLocalization.primeSpectrumOrderIso M (B ⊗[A] K)
  let g := IsLocalization.primeSpectrumOrderIso N (D ⊗[T] C)
  have dis (p : PrimeSpectrum (D ⊗[T] C)) :
      Disjoint (M : Set B) (PrimeSpectrum.comap f (g p).val).asIdeal := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hp
    apply Set.disjoint_left.mp (g p).property _ hp
    exact ⟨algebraMap A T x,mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hx)),(comm x).symm⟩
  apply krullDim_le_of_strictMono (fun p => e.symm ⟨PrimeSpectrum.comap f (g p).val,dis p⟩)
  exact fun _ _ h => e.symm.strictMono (mono (g.strictMono h))

theorem generic_dim_over_extension [Algebra T B] [IsScalarTower A T B]
    (inj : Function.Injective (algebraMap A T)) :
    ringKrullDim (B ⊗[T] C) ≤ ringKrullDim (B ⊗[A] K) :=
  generic_dim_of_comap A B K T B C (RingHom.id B) (fun _ _ h => h) inj
    (fun x => IsScalarTower.algebraMap_apply A T B x)

theorem generic_dim_over_localized_extension [Algebra B D] (M : Submonoid B)
    [IsLocalization M D] (inj : Function.Injective (algebraMap A T))
    (comm : ∀ x : A, algebraMap B D (algebraMap A B x) = algebraMap T D (algebraMap A T x)) :
    ringKrullDim (D ⊗[T] C) ≤ ringKrullDim (B ⊗[A] K) :=
  generic_dim_of_comap A B K T D C (algebraMap B D)
    (fun _ _ h => (IsLocalization.primeSpectrumOrderIso M D).strictMono h) inj comm

#print axioms generic_dim_over_extension
#print axioms generic_dim_over_localized_extension
end Q473Plus.Effect.RelativeConstants
