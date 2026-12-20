import AtlasSectionRowFormula19
import AtlasSectionDifferentialTest19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

theorem spanTest19_realize [IsDomain R] (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (B : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (W : Fin b → Fin m → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (pass : Query.holds id (spanTest19 E f B W) (algebraMap L Ω ∘ y)) :
    ∀ z ∈ Set.range x, D L R z ∈
        Submodule.span R (Set.range (fun j => D L R (x (f j)))) := by
  let ev := fun q => chartExpression x (specializeGraphParameter (K:=K) y q)
  refine span_rows19 x f (fun t j => ev (partial19 j (E.get t)))
    (fun i t => ev (B i t)) (fun i k => ev (W i k)) ?_ ?_
  · intro t
    have mem : (specializeGraphParameter y (E.get t)).poly id ∈
        RingHom.ker (aeval (R := L) x).toRingHom := by
      rw [rel]
      exact Ideal.subset_span ⟨specializeGraphParameter y (E.get t),
        List.mem_map.mpr ⟨_,E.get_mem t,rfl⟩,rfl⟩
    have hz : chartExpression x (specializeGraphParameter y (E.get t)) = 0 :=
      (expression_aeval x _).symm.trans (RingHom.mem_ker.mp mem)
    unfold ev
    rw [← gradient19,hz,map_zero]
  · intro i j
    rw [spanTest19,overlapConj_base] at pass
    have h := ((sectionTests19_iff y _ _ _ x full rel).mp (pass i)).1 j
    simpa only [specializeGraphParameter,chartExpression,rowSum19_eval,kronecker19_eval,
      sub_eq_zero,ev] using h
#print axioms spanTest19_realize
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
