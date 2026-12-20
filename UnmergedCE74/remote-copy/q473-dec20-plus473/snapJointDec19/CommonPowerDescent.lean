import CommonCheckedDescent
import CommonDecided
import AtlasRecursiveGeometry
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n c m b : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4200

theorem powerMap_descends (model : Query K (Fin c)) (z : Fin c → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin b → Formula K (Fin m ⊕ Fin c))
    (cov : coversPatch model (basicPatch E w) (vanishes F) (graphEqs G) z)
    (total : mapsToTarget (vanishes E) (vanishes F) (graphEqs G) z)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
      ∃ (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
        (α : L) (field : Coeff) (rep : Payload.Represents field α) (ticket : ℕ),
        equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true ∧
        H i = E.map (specializeGraphParameter y) ∧ i ∈ liveIndices H ∧
        IsReduced (affineEquations (F.map (specializeGraphParameter y))) ∧
        ∃ j : Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter y)))) ⟶
          pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))),
          IsOpenImmersion j ∧
          j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
            Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations (F.map (specializeGraphParameter y))))) ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧
              ratioDimension (equationBase H) D = dim) :
    AtlasPowerMap a := by
  classical
  obtain ⟨L,nf,fin,_,y,hy,ok⟩ :=
    descendChecked model (basicPatch E w) (vanishes E) (vanishes F) (graphEqs G) z cov total
  letI : Countable L := Function.Injective.countable (NumberField.integralBasis L).repr.injective
  letI : Encodable L := Encodable.ofCountable _
  obtain ⟨H,i,α,f,rep,t,h,eq,live,red,j,op,base,empty,d,pos,dim,gen⟩ := realize L y hy
  exact powerMap_decided (a := a) (n := n) model y H i α f rep ref t h E w F G
    (ok α f rep) eq live j base empty pos dim gen
#print axioms powerMap_descends
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
