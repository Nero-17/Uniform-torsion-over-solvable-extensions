import SearchHitReduced
import SearchBranchClose
import SearchGraphNonempty
import CommonHitData
import CommonSourceReduced
import CommonTupleGen
import Q473Plus.Effect.FiniteRelations
import CommonCheckedDescent
import CommonDecided
import AtlasRecursiveGeometry
open scoped TensorProduct
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n c m b : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 5200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem powerMap_hit_checked (model : Query K (Fin c)) (z : Fin c → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (P : List (Formula K (Fin m))) (hp : relations x P) (f : Formula K (Fin (m+c)))
    (G : Fin b → Formula K (Fin (m+1) ⊕ Fin c))
    (cov : coversPatch model (basicPatch E w) (vanishes (sourceParamTable P f)) (graphEqs G) z)
    (total : mapsToTarget (vanishes E) (vanishes (sourceParamTable P f)) (graphEqs G) z)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Algebra.adjoin K (Set.range y) = ⊤ →
      Query.holds id (regularGraph model (basicPatch E w) (vanishes E)
        (vanishes (sourceParamTable P f)) (graphEqs G)) (fun i => (y i : AlgebraicClosure K)) →
      ∃ (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
        (α : L) (field : Coeff) (rep : Payload.Represents field α) (ticket : ℕ),
        equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true ∧
        H i = E.map (specializeGraphParameter y) ∧ i ∈ liveIndices H ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧
              ratioDimension (equationBase H) D = dim)
    (sourceIrr : ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L],
      IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t)
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
    (targetIrr : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [DecidableEq L] [Encodable L] [FiniteDimensional K L]
      (H : Fin b → List (Formula L (Fin b))) (α : L) (field : Coeff)
      (rep : Payload.Represents field α) (ticket : ℕ),
      equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true →
      GeometricallyIrreducible (equationBase H)) :
    CheckedGraphAt a n := by
  classical
  let F := sourceParamTable P f
  let q := regularGraph model (basicPatch E w) (vanishes E) (vanishes F) (graphEqs G)
  obtain ⟨u,hu⟩ := Degree.lefschetz_tuple q z
    ((regularGraph_spec model (basicPatch E w) (vanishes E) (vanishes F) (graphEqs G) z).mpr ⟨cov,total⟩)
  let L := IntermediateField.adjoin K (Set.range u)
  obtain ⟨nf,_,y,hy⟩ := Degree.lefschetz_field (K := K) u
  letI : NumberField L := nf
  letI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  letI : Countable L := Function.Injective.countable (NumberField.integralBasis L).repr.injective
  letI : Encodable L := Encodable.ofCountable _
  have check : Query.holds id q (fun i => (y i : AlgebraicClosure K)) := by rwa [funext hy]
  obtain ⟨H,i,α,field,rep,t,h,eq,live,empty,d,pos,dim,gen⟩ := realize L y (Degree.tuple_generates u y hy) check
  obtain ⟨Q,hQ⟩ := Payload.finite_relations (K := K) y
  have genY := Degree.tuple_generates u y hy
  have covY := ((regularGraph_spec model (basicPatch E w) (vanishes E)
    (vanishes F) (graphEqs G) (fun i => (y i : AlgebraicClosure K))).mp check).1
  obtain ⟨v,hv⟩ := covY.2.1
  obtain ⟨u',hu',_⟩ := covY.2.2 v hv
  letI := graphSource_nonempty F y u' hu'
  letI := sourceIrr L
  letI red := checkedSource_reduced y C base x hx genY P Q hp hQ f F rfl
  obtain ⟨j,op,sourceBase⟩ := sourcePrincipalOpen C base x y hx genY P Q hp hQ f
    (chartExpression (tensorGenerators (K:=K) x y) f) rfl
    (F.map (specializeGraphParameter y)) (sourceParamTable_spec y P f)
  letI : IsOpenImmersion j := op
  have accept : fieldDecision decideAtlas α field rep (closeParams y q) = true :=
    (closeParams_spec (Ω := AlgebraicClosure K) α field rep y q).mpr check
  have geom := targetIrr L H α field rep t h
  exact CheckedGraphAt.graph (a := a) (n := n) (m := m+1) L model y H i α field rep t h
    E w F G accept eq live j sourceBase geom pos dim gen
#print axioms powerMap_hit_checked
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
