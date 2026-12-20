import AtlasSectionGlueParam
import AtlasSectionPointEval
import AtlasOverlapParam
import CommonJointFull
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
set_option maxHeartbeats 4000000
theorem section_model {b c p q n r : ℕ}
    (z : Fin c → ℂ) (u : Fin p → ℂ) (w : Fin q → ℂ)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (k : Fin b)
    (N : Formula K (Fin b ⊕ Fin (c+(p+q))))
    (F : Fin r → List (Formula K (Fin n ⊕ Fin (c+(p+q)))))
    (l s i j : Fin r → Fin n)
    (extra : Query K (Fin (c+(p+q))))
    (ok : Query.holds id extra (Fin.append z (Fin.append u w)))
    (hn : Query.holds id (sectionPointQuery
      ((T k).map (fun a => a.relabel (Sum.map id (Fin.castAdd (p+q))))) N)
      (Fin.append z (Fin.append u w)))
    (hg : ∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a))
      (Fin.append z (Fin.append u w)))
    (applyData : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin (c+(p+q)) → L),
      let H := fun a => (T a).map (specializeGraphParameter (y ∘ Fin.castAdd (p+q)))
      Query.holds id extra (fun a => (y a : AlgebraicClosure K)) →
      Query.holds id (sectionPointQuery
        ((T k).map (fun a => a.relabel (Sum.map id (Fin.castAdd (p+q))))) N)
        (fun a => (y a : AlgebraicClosure K)) →
      (∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a))
        (fun a => (y a : AlgebraicClosure K))) →
      ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
        ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
          [IsProper (equationBase H)]
          [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
          allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
          NegativeSectionProof (equationBase H) dim) :
    ∃ (d : ℕ) (f : Fin c → Fin d) (v : Fin d → ℂ) (model : Query K (Fin d)),
      v ∘ f = z ∧ Query.holds id model v ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin d → L),
        Query.holds id model (fun a => (y a : AlgebraicClosure K)) →
        let H := fun a => (T a).map (specializeGraphParameter (y ∘ f))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
            NegativeSectionProof (equationBase H) dim := by
  let V := Fin.append z (Fin.append u w)
  let G := fun a => sectionGlueParam (F a) (l a) (s a) (i a) (j a)
  let B := sectionPointQuery ((T k).map (fun a => a.relabel (Sum.map id
    (Fin.castAdd (p+q))))) N
  refine ⟨_,Fin.castAdd (p+q),V,.both extra (.both B (overlapConj 1 G)),?_,
    ⟨ok,hn,(overlapConj_base G V).mpr hg⟩,?_⟩
  · funext a
    simp [V]
  intro L nf fin dec enc y check
  exact applyData L y check.1 check.2.1 ((overlapConj_base G _).mp check.2.2)
#print axioms section_model
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
