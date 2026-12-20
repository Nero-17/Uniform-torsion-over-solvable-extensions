import CommonSectionFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem dominantCheckedHit [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    [IsDomain (affineEquations (E.map (specializeGraphParameter z)))]
    (φ : Spec (CommRingCat.of (affineEquations ((sourceParamTable P f).map (specializeGraphParameter z)))) ⟶
      Spec (CommRingCat.of (affineEquations (E.map (specializeGraphParameter z)))))
    [IsDominant φ]
    (sq : φ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations (E.map (specializeGraphParameter z))))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations ((sourceParamTable P f).map (specializeGraphParameter z))))))
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (refs : SchemeCitations)
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
      ∃ (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
        (α : L) (field : Coeff) (rep : Payload.Represents field α) (ticket : ℕ),
        equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true ∧
        H i = E.map (specializeGraphParameter y) ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    HitPowerData a := by
  refine hitDominantJoin model z ok E P f φ sq C base x hx hp ?_
  intro d i w g L nf fin dec enc y gen check
  let T := E.map (fun p => p.relabel (Sum.map id i))
  obtain ⟨cov,_⟩ := (regularGraph_spec (model.rename i) (basicPatch T w) (vanishes T)
    (vanishes (sourceParamTable P (sourceRelabel (m := m) i f))) (graphEqs g) _).mp check
  have h := (holds_rename id i model (fun j => (y j : AlgebraicClosure K))).mp cov.1
  obtain ⟨H,j,α,field,rep,t,pass,same,empty,dim,pos,eq,sec⟩ := realize L (y ∘ i) h
  have liveIndex : j ∈ liveIndices H := by
    rw [liveIndices, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      nonemptyTest_geometric (AlgebraicClosure K),same,← specializeGraphParameter_relabel_list]
    obtain ⟨pt,hpt⟩ := cov.2.1
    exact ⟨pt,((basicPatch_spec (Ω := AlgebraicClosure K) y pt T w).mp hpt).1⟩
  refine ⟨H,j,α,field,rep,t,pass,same,liveIndex,empty,dim,pos,eq,?_⟩
  intro inst
  exact (sec (inst := inst)).ratio refs eq pos
#print axioms dominantCheckedHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
