import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field
namespace Q473Plus.Effect.RankTables
open scoped TensorProduct

theorem etaleReduced (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] : IsReduced S := by
  let F := FractionRing R
  have := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[R] S)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := R) (A := F) (B := S))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R F))

theorem smoothReducedRing (K S : Type*) [Field K] [CommRing S] [Algebra K S]
    [Algebra.Smooth K S] : IsReduced S := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro p hp
  obtain ⟨f,hf,n,_,_,_⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p)
  have := etaleReduced (MvPolynomial (Fin n) K) (Localization.Away f)
  have hz := (hx.map (algebraMap S (Localization.Away f))).eq_zero
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) x).mp hz
  exact (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x).mpr
    ⟨⟨s.val, by obtain ⟨k,hk⟩ := s.property; rw [Ideal.mem_primeCompl_iff,← hk]; exact fun h => hf (hp.isPrime.mem_of_pow_mem k h)⟩,hs⟩

open AlgebraicGeometry CategoryTheory
theorem smoothReduced {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K))
    [Smooth π] : AlgebraicGeometry.IsReduced X := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover X X.affineCover]
  intro i
  have hh : Smooth (X.affineCover.f i ≫ π) := inferInstance
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (X.affineCover.f i ≫ π)
  have hh2 : Smooth (Spec.map φ) := hφ.symm ▸ hh
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hh2
  apply (affine_isReduced_iff _).mpr
  letI := φ.hom.toAlgebra
  exact @smoothReducedRing K _ _ _ _ hh2
end Q473Plus.Effect.RankTables
