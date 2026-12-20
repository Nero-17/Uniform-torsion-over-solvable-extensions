import AtlasSectionTangentTest19
import AtlasSectionLiftDerivation19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def differentialTest19 (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  .both (dualTest19 E f V) (overlapConj 1 fun i => tangentTest19 E (V i))

theorem differentialTest19_realize [IsDomain R] (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (pass : Query.holds id (differentialTest19 E f V) (algebraMap L Ω ∘ y)) :
    ∃ δ : Fin m → Derivation L R R, ∀ i j, δ i (x (f j)) = if j=i then 1 else 0 := by
  rw [differentialTest19,Query.holds,overlapConj_base,dualTest19_iff y E f V x full rel] at pass
  have each (i : Fin m) : ∃ δ : Derivation L R R, ∀ j,
      δ (x j) = chartExpression x (specializeGraphParameter y (V i j)) := by
    obtain ⟨φ,hφ⟩ := tangentTest19_lift y E (V i) x full rel (pass.2 i)
    exact lift_derivation19 x _ full φ hφ
  choose δ hδ using each
  exact ⟨δ,fun i j => (hδ i (f j)).trans (pass.1 i j)⟩
#print axioms differentialTest19_realize
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
