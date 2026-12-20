import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def dualTest19 (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  overlapConj 1 fun i => sectionTests19 E
    (fun j => .sub (V i (f j)) (.coeff (if j = i then 1 else 0))) (fun j : Fin 0 => Fin.elim0 j)

theorem dualTest19_iff [IsDomain R] (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y))) :
    Query.holds id (dualTest19 E f V) (algebraMap L Ω ∘ y) ↔
      ∀ i j, chartExpression x (specializeGraphParameter y (V i (f j))) =
        if j = i then 1 else 0 := by
  rw [dualTest19,overlapConj_base]
  simp only [sectionTests19_iff y _ _ _ x full rel]
  simp only [IsEmpty.forall_iff, and_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : j = i <;> simp [specializeGraphParameter,chartExpression,sub_eq_zero,h]

theorem coordinate_span19 (x : Fin b → R) (f : Fin m → Fin b)
    (V : Fin b → Fin m → R)
    (h : ∀ i, D L R (x i) = ∑ j, V i j • D L R (x (f j))) :
    ∀ z ∈ Set.range x, D L R z ∈
        Submodule.span R (Set.range (fun j => D L R (x (f j)))) := by
  rintro _ ⟨i,rfl⟩
  rw [h i]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
#print axioms dualTest19_iff
#print axioms coordinate_span19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
