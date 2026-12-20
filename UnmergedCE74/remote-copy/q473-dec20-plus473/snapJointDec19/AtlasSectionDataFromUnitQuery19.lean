import AtlasSectionDataFromFormulas19
import AtlasSectionUnitQuery19
import AtlasSectionCleared19
import AtlasSectionDerivativeDual19
import AtlasSectionDifferentialTransitions19
import AtlasSectionFourDetCharts19
import Q473Plus.Effect.DeterminantNorm
import AtlasSectionFrameDetCross19
import AtlasSectionFourCharts19
import AtlasSectionCanonicalCoords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
theorem sectionDataFromUnitQuery19 {L Ω F : Type} [Field L] [Field Ω] [Field F]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [Algebra L F] {r p c m : ℕ}
    (E : Fin r → List (Formula K (Fin p ⊕ Fin c)))
    (P Q W : Fin r → Formula K (Fin p ⊕ Fin c)) (z : Fin c → L)
    (pass : Query.holds id (overlapConj 1 fun j => regularSectionQuery19 (E j) (P j) (Q j) (W j))
      (algebraMap L Ω ∘ z))
    (A : Fin r → Subalgebra L F) (x : ∀ j, Fin p → A j)
    (gen : ∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤)
    (rel : ∀ j, relations (x j) ((E j).map (specializeGraphParameter z)))
    (h : Fin r → Fˣ) (e : ℕ) (i : Fin r)
    (dx : Fin r → Fin m → KaehlerDifferential L F)
    (T : Fin r → Matrix (Fin m) (Fin m) F)
    (mat : ∀ j k, dx j k = ∑ l, T j l k • dx i l)
    (cross :
      let num := fun j => chartExpression (x j) (specializeGraphParameter z (P j))
      let den := fun j => chartExpression (x j) (specializeGraphParameter z (Q j))
      ∀ j, (num j : F) * (h j : F) * (T j).det ^ e * (den i : F) =
        (num i : F) * (h i : F) * (den j : F)) :
    ∃ (num den inv : ∀ j, A j) (T : Fin r → Matrix (Fin m) (Fin m) F),
      (∀ j, den j * inv j = 1) ∧ (num i : F) ≠ 0 ∧
      (∀ j k, dx j k = ∑ l, T j l k • dx i l) ∧
      ∀ j, (num j : F) * (h j : F) * (T j).det ^ e * (den i : F) =
        (num i : F) * (h i : F) * (den j : F) := by
  rw [overlapConj_base] at pass
  refine ⟨fun j => chartExpression (x j) (specializeGraphParameter z (P j)),
    fun j => chartExpression (x j) (specializeGraphParameter z (Q j)),
    fun j => chartExpression (x j) (specializeGraphParameter z (W j)),
    T,?_,?_,mat,cross⟩
  · intro j
    exact ((regularSectionQuery19_iff (Ω := Ω) z (E j) (P j) (Q j) (W j)
      (x j) (gen j) (rel j)).mp (pass j)).1
  · intro h
    exact ((regularSectionQuery19_iff (Ω := Ω) z (E i) (P i) (Q i) (W i)
      (x i) (gen i) (rel i)).mp (pass i)).2 (Subtype.ext h)
#print axioms sectionDataFromUnitQuery19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


