import AtlasSection21MatrixPass
import AtlasSection21Regular
import AtlasSection21MatricesEncode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [Algebra K ℂ] {b c m r : ℕ}

theorem section_atlas_join21 (R : Fin r → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (rel : ∀ i, relations (x i) ((E i).map (specializeGraphParameter z)))
    (f : Fin r → Fin m → Fin b)
    (matrices :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (V : Fin r → Fin m → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (W : Fin r → Fin b → Fin m → Formula K (Fin b ⊕ Fin (c+d))),
      let G := fun i => (E i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      ∃ B : ∀ i, Fin b → Fin (G i).length → Formula K (Fin b ⊕ Fin (c+d)),
        Query.holds id (overlapConj 1 fun i => frameTest19 (G i) (f i) (V i) (B i) (W i))
          (Fin.append z u))
    (P Q W : Fin r → Formula K (Fin b ⊕ Fin c))
    (unit : ∀ i, chartExpression (x i) (specializeGraphParameter z (Q i)) *
      chartExpression (x i) (specializeGraphParameter z (W i)) = 1)
    (nonzero : ∀ i, chartExpression (x i) (specializeGraphParameter z (P i)) ≠ 0) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (V : Fin r → Fin m → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (W' : Fin r → Fin b → Fin m → Formula K (Fin b ⊕ Fin (c+d))),
      let G := fun i => (E i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      ∃ B : ∀ i, Fin b → Fin (G i).length → Formula K (Fin b ⊕ Fin (c+d)),
        Query.holds id (.both
          (overlapConj 1 fun i => regularSectionQuery19 (G i)
            ((P i).relabel (Sum.map id (Fin.castAdd d)))
            ((Q i).relabel (Sum.map id (Fin.castAdd d)))
            ((W i).relabel (Sum.map id (Fin.castAdd d))))
          (overlapConj 1 fun i => frameTest19 (G i) (f i) (V i) (B i) (W' i)))
          (Fin.append z u) := by
  obtain ⟨d,u,V,A,B,pass⟩ := matrices
  refine ⟨d,u,V,A,B,?_⟩
  rw [Query.holds]
  refine ⟨?_,pass⟩
  rw [overlapConj_base]
  intro i
  apply (regularSectionQuery19_append21 z u (E i) (P i) (Q i) (W i)).mpr
  exact (regularSectionQuery19_iff (Ω := ℂ) z (E i) (P i) (Q i) (W i)
    (x i) (full i) (rel i)).mpr ⟨unit i, nonzero i⟩
#print axioms section_atlas_join21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


