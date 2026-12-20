import AtlasSectionTangent19
import AtlasSectionDualTest19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def tangentTest19 (E : List (Formula K (Fin b ⊕ Fin c)))
    (V : Fin b → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  sectionTests19 E (fun t : Fin E.length => tangentFormula19 V (E.get t))
    (fun j : Fin 0 => Fin.elim0 j)

theorem tangentTest19_lift [IsDomain R] (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (V : Fin b → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (pass : Query.holds id (tangentTest19 E V) (algebraMap L Ω ∘ y)) :
    ∃ φ : R →ₐ[L] TrivSqZeroExt R R,
      ∀ i, φ (x i) = ⟨x i, chartExpression x (specializeGraphParameter y (V i))⟩ := by
  rw [tangentTest19,sectionTests19_iff y _ _ _ x full rel] at pass
  apply tangent_lift19 x full _ rel
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have hz : chartExpression x (specializeGraphParameter y p) = 0 := by
    rw [← expression_aeval]
    have mem : (specializeGraphParameter y p).poly id ∈
        RingHom.ker (aeval (R := L) x).toRingHom := by
      rw [rel]
      exact Ideal.subset_span ⟨specializeGraphParameter y p, List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩
    exact RingHom.mem_ker.mp mem
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hp
  have hh := tangent_eval19 y x V (E.get t)
  apply TrivSqZeroExt.ext
  · exact hh.1.trans hz
  · exact hh.2.trans (pass.1 t)
#print axioms tangentTest19_lift
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
