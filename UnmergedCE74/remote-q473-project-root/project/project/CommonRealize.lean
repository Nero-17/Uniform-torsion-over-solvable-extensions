import CommonSpecialize
namespace Q473Plus.Effect.Atlas.Query
open AlgebraicGeometry CategoryTheory Payload
variable {K L Ω A R : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field L] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
  [CommRing A] [IsDomain A] [Algebra L A] [Algebra.FiniteType L A]
  [CommRing R] [Algebra L R] [IsReduced R] [Algebra.FiniteType L R]
  {c m n : ℕ}

def basicPatch (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c)) :
    Query K (Fin n ⊕ Fin c) := .both (vanishes E) (.atom (.neg (.zero w)))

theorem basicPatch_spec (a : Fin c → L) (x : Fin n → Ω)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c)) :
    holds id (basicPatch E w) (Sum.elim x (algebraMap L Ω ∘ a)) ↔
    (∀ p ∈ E.map (specializeGraphParameter a), chartExpression x p = 0) ∧
      chartExpression x (specializeGraphParameter a w) ≠ 0 := by
  simp only [basicPatch,holds,vanishes_spec,Test.holds,eval_specializeGraphParameter,ne_eq]

theorem realizeRegular (model : Query K (Fin c)) (a : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin n → Formula K (Fin m ⊕ Fin c))
    (h : holds id (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G)) (algebraMap L Ω ∘ a))
    {T : Scheme.{0}} [IsIntegral T] (j : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion j]
    (coord : Fin n → A) (full : Algebra.adjoin L (Set.range coord) = ⊤)
    (rel : relations coord (E.map (specializeGraphParameter a)))
    (r : Fin m → R) (span : Algebra.adjoin L (Set.range r) = ⊤)
    (src : relations r (F.map (specializeGraphParameter a))) :
    holds id model (algebraMap L Ω ∘ a) ∧ chartExpression coord (specializeGraphParameter a w) ≠ 0 ∧
    ∃ σ : A →ₐ[L] R, (∀ i, σ (coord i) = chartExpression r (specializeGraphParameter a (G i))) ∧
      IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j) := by
  obtain ⟨cov,tot⟩ := (regularGraph_spec _ _ _ _ _ _).mp h
  obtain ⟨y,hy⟩ := cov.2.1
  obtain ⟨eqs,nz⟩ := (basicPatch_spec a y E w).mp hy
  obtain ⟨u,hu⟩ := (algebra_assignment coord full _ rel y).mp eqs
  have live : chartExpression coord (specializeGraphParameter a w) ≠ 0 := by
    intro e
    apply nz
    rw [← show (fun i => u (coord i)) = y from funext hu,← ring_expression_map u coord,e,map_zero]
  refine ⟨cov.1,live,cov.fromTransfer _ tot j _ live coord ?_ full _ rel r span _ src
    (fun i => specializeGraphParameter a (G i)) (fun x => vanishes_spec a x F)
    (fun y => (vanishes_spec a y E).mp) (fun x y => (graphEqs_spec a x y G).mp)⟩
  intro v hv
  refine (basicPatch_spec a _ E w).mpr ⟨(algebra_assignment coord full _ rel _).mpr
    ⟨v,fun _ => rfl⟩,?_⟩
  change chartExpression (fun i => v (coord i)) _ ≠ 0
  rwa [← ring_expression_map v coord]
#print axioms realizeRegular
end Q473Plus.Effect.Atlas.Query
