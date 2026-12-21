import Mathlib
namespace Q473Plus.Effect.Degree
open Algebra KaehlerDifferential
open scoped TensorProduct
theorem smooth_of_split_differentials (K L A : Type*) [CommRing K] [CommRing L] [CommRing A]
    [Algebra K L] [Algebra K A] [Algebra L A] [IsScalarTower K L A] [FormallySmooth K A]
    (r : KaehlerDifferential K A →ₗ[A] (A ⊗[L] KaehlerDifferential K L))
    (h : r.comp (mapBaseChange K L A) = LinearMap.id) : FormallySmooth L A := by
  have sur := KaehlerDifferential.map_surjective K L A
  have e := (exact_mapBaseChange_map K L A).split_tfae'.out 2 1
  obtain ⟨inj,split⟩ := e.mp ⟨sur,r,h⟩
  refine ⟨(Module.Projective.iff_split_of_projective _ sur).mpr split,?_⟩
  have hz (x : H1Cotangent L A) : x = 0 := by
    have hx : H1Cotangent.δ K L A x = 0 := by
      apply inj
      rw [map_zero]
      exact (H1Cotangent.exact_δ_mapBaseChange K L A _).mpr ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (H1Cotangent.exact_map_δ K L A x).mp hx
    rw [Subsingleton.elim y 0,map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
#print axioms smooth_of_split_differentials
end Q473Plus.Effect.Degree
