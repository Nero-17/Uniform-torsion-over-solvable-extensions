import AtlasSection21Model
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [Algebra K ℂ] {b c m r : ℕ}
theorem section_model_exact21 (R : Fin r → Type) [∀ i, CommRing (R i)]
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
    ∃ (d : ℕ) (u : Fin d → ℂ) (v : Fin (c+d) → ℂ) (test : SectionTest21 K r b m (c+d)),
      v = Fin.append z u ∧
      test.E = (fun i => (E i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))) ∧
      test.P = (fun i => (P i).relabel (Sum.map id (Fin.castAdd d))) ∧
      test.Q = (fun i => (Q i).relabel (Sum.map id (Fin.castAdd d))) ∧
      test.W = (fun i => (W i).relabel (Sum.map id (Fin.castAdd d))) ∧
      test.f = f ∧ Query.holds id test.query v := by
  obtain ⟨d,u,V,A,B,pass⟩ := section_atlas_test21 R x full z E rel f base coord P Q W unit nonzero
  let test : SectionTest21 K r b m (c+d) :=
    ⟨(fun i => (E i).map fun (p : Formula K (Fin b ⊕ Fin c)) => p.relabel (Sum.map id (Fin.castAdd d))),
      (fun i => (P i).relabel (Sum.map id (Fin.castAdd d))),
      (fun i => (Q i).relabel (Sum.map id (Fin.castAdd d))),
      (fun i => (W i).relabel (Sum.map id (Fin.castAdd d))),f,V,B,A⟩
  refine ⟨d,u,Fin.append z u,test,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact pass
#print axioms section_model_exact21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
