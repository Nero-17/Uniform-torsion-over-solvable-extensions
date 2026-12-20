import AtlasSection21Atlas
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200

structure SectionTest21 (K : Type) [Field K] (r p m c : ℕ) where
  E : Fin r → List (Formula K (Fin p ⊕ Fin c))
  P : Fin r → Formula K (Fin p ⊕ Fin c)
  Q : Fin r → Formula K (Fin p ⊕ Fin c)
  W : Fin r → Formula K (Fin p ⊕ Fin c)
  f : Fin r → Fin m → Fin p
  V : Fin r → Fin m → Fin p → Formula K (Fin p ⊕ Fin c)
  B : ∀ j, Fin p → Fin (E j).length → Formula K (Fin p ⊕ Fin c)
  A : Fin r → Fin p → Fin m → Formula K (Fin p ⊕ Fin c)

variable {K : Type} [Field K] {b c m r : ℕ}

def SectionTest21.query (test : SectionTest21 K r b m c) : Query K (Fin c) :=
  .both (overlapConj 1 fun i => regularSectionQuery19 (test.E i) (test.P i) (test.Q i) (test.W i))
    (overlapConj 1 fun i => frameTest19 (test.E i) (test.f i) (test.V i) (test.B i) (test.A i))

variable [Algebra K ℂ]
theorem section_model21 (R : Fin r → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (rel : ∀ i, relations (x i) ((E i).map (specializeGraphParameter z)))
    (f : Fin r → Fin m → Fin b)
    (base : ∀ i, Module.Basis (Fin m) (R i) (KaehlerDifferential ℂ (R i)))
    (coord : ∀ i k, base i k = D ℂ (R i) (x i (f i k)))
    (P Q W : Fin r → Formula K (Fin b ⊕ Fin c))
    (unit : ∀ i, chartExpression (x i) (specializeGraphParameter z (Q i)) *
      chartExpression (x i) (specializeGraphParameter z (W i)) = 1)
    (nonzero : ∀ i, chartExpression (x i) (specializeGraphParameter z (P i)) ≠ 0) :
    ∃ (d : ℕ) (v : Fin (c+d) → ℂ) (test : SectionTest21 K r b m (c+d)),
      v ∘ Fin.castAdd d = z ∧ Query.holds id test.query v := by
  obtain ⟨d,u,V,A,B,pass⟩ := section_atlas_test21 R x full z E rel f base coord P Q W unit nonzero
  refine ⟨d,Fin.append z u,
    ⟨(fun i => (E i).map fun (p : Formula K (Fin b ⊕ Fin c)) => p.relabel (Sum.map id (Fin.castAdd d))),
      (fun i => (P i).relabel (Sum.map id (Fin.castAdd d))),
      (fun i => (Q i).relabel (Sum.map id (Fin.castAdd d))),
      (fun i => (W i).relabel (Sum.map id (Fin.castAdd d))),f,V,B,A⟩,?_,?_⟩
  · funext i
    simp
  · exact pass
#print axioms section_model21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

