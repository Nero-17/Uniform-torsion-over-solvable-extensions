import AtlasSectionRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionSpecializeAtDimension [Algebra K ℂ] {c b n r : ℕ}
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (l₀ l₁ : Fin b → Fin c) (k a : Fin b) (extra : Query K (Fin c))
    (N : Formula K (Fin b ⊕ Fin c)) (F : Fin r → List (Formula K (Fin n ⊕ Fin c)))
    (l s i o : Fin r → Fin n)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      let H := fun k => (T k).map (specializeGraphParameter y)
      Query.holds id extra (fun u => (y u : AlgebraicClosure K)) →
      ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
        [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
        Nonempty (SectionChartData H y a N F l s i o)) :
    ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id (.both (.both (markedPair (T j) l₀ l₁ k) (.both extra
        (.both (sectionPointQuery (T a) N) (overlapConj 1
        (fun u => sectionGlueParam (F u) (l u) (s u) (i u) (o u))))))
        (.both (liveJacobianParam T G B D) (projectiveParam T j)))
        (fun u => (y u : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      ∀ dim : ℕ, topologicalKrullDim (equationTarget H) = dim →
        ∀ [inst : IsIntegral (equationTarget H)],
          NegativeSectionProof (equationBase H) dim := by
  classical
  intro L nf fin dec enc y check H dim hdim inst
  obtain ⟨_, d, _, hd, proof⟩ :=
    sectionRealize19 T j G B D l₀ l₁ k a extra N F l s i o ref empty charts L y check
  have same : (d : WithBot ENat) = (dim : WithBot ENat) := hd.symm.trans hdim
  have eq : d = dim := by exact_mod_cast same
  subst d
  exact proof
#print axioms sectionSpecializeAtDimension
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
