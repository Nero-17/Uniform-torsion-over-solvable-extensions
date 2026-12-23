import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Q473.FF1240

universe u

theorem affine_self_flat_data {R B : CommRingCat.{u}} [IsDomain R]
    (φ : R ⟶ B) (hf : IsFinite (Spec.map φ)) (hs : Surjective (Spec.map φ))
    (hp : AlgebraicGeometry.Flat (pullback.fst (Spec.map φ) (Spec.map φ))) :
    letI : Algebra R B := φ.hom.toAlgebra
    Function.Injective (algebraMap R B) ∧ Module.Finite R B ∧
      Module.Flat B (B ⊗[R] B) := by
  letI : Algebra R B := φ.hom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · have hsurj : Function.Surjective (PrimeSpectrum.comap φ.hom) := hs.surj
    obtain ⟨P, hP⟩ := hsurj (⟨⊥, inferInstance⟩ : PrimeSpectrum R)
    have hzero : P.asIdeal.comap φ.hom = ⊥ := congrArg PrimeSpectrum.asIdeal hP
    intro x y hxy
    change φ.hom x = φ.hom y at hxy
    have hm : x - y ∈ P.asIdeal.comap φ.hom := by
      change φ.hom (x - y) ∈ P.asIdeal
      rw [map_sub, hxy, sub_self]
      exact P.asIdeal.zero_mem
    rw [hzero, Ideal.mem_bot] at hm
    exact sub_eq_zero.mp hm
  · exact (IsFinite.SpecMap_iff φ).mp hf
  · letI : AlgebraicGeometry.Flat
        (pullback.fst (Spec.algebraMap R B) (Spec.algebraMap R B)) := hp
    have hc : AlgebraicGeometry.Flat
        ((pullbackSpecIso R B B).inv ≫
          pullback.fst (Spec.algebraMap R B) (Spec.algebraMap R B)) := by
      infer_instance
    rw [pullbackSpecIso_inv_fst'] at hc
    apply RingHom.flat_algebraMap_iff.mp
    exact AlgebraicGeometry.Flat.SpecMap_iff.mp hc

end Q473.FF1240
