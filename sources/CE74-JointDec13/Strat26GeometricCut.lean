import Strat26PolyCut
import Strat26Dominance
import AtlasStrat23BaseDrop
import Strat26OpenCut
import Seed26PolyCount
set_option backward.isDefEq.respectTransparency false
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query CategoryTheory
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (batch : ∀ n, (ℕ → F n) → List (CutPlan J D))
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
local notation "tables" => (fun n c => plannedCells J D (batch n c))
local notation "N" => reserve J D F cs f tables

open Payload.GeometricFamily.Ranked.ChildTags Cardinal
open Strat22
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
local notation "familyOf" => Strat23Support.tableFamily J F cs f N (D := D)
local notation "tableGood" => (fun y : wideNode J D => Payload.GeometricFamily.FibreAt (familyOf y) ℂ)
local notation "tableSize" => (fun y : wideNode J D => size (familyOf y))
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 5200
open Topology
def Strat26BranchModel {K M : Type} [Field K] [Field M]
    (G : GeometricFamily K) (b : Ranked M) : Prop :=
  G.FibreAt ℂ ∧
  (∃ j : ↥(closure G.base) → ↥(b.family.base), IsInducing j) ∧
  ∀ x ∈ G.base, ∃ y ∈ b.family.base,
    ∃ j : ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {x})) →
      ↥(Subtype.val ⁻¹' b.family.total : Set ↥(b.family.π ⁻¹' {y})), IsInducing j

include e in
theorem strat26BranchBound (u : wideNode J D) {M : Type} [Field M] (b : Ranked M)
    (model : Strat26BranchModel (familyOf u) b) :
    ChartBound (familyOf u) b.rank := by
  obtain ⟨x,n,A,G⟩ := u
  haveI : Finite (baseIndex x) := Finite.of_injective _ (baseEquiv x).injective
  haveI : Finite (pointIndex J x) := Finite.of_injective _ (pointEquiv J e x).injective
  obtain ⟨H,r,d,bd,fd⟩ := b
  obtain ⟨promise,⟨j,hj⟩,fibres⟩ := model
  have good : Good (familyOf ⟨x,n,A,G⟩) := Strat23Support.chartGood _ _ promise
  obtain ⟨a,eq,locality,rank⟩ := attained good
  refine ⟨a,eq,locality,?_,?_⟩
  · have bound := leastFibreBound good r (by
      intro t ht
      obtain ⟨y,hy,i,hi⟩ := fibres t ht
      exact lt_of_le_of_lt hi.topologicalKrullDim_le (fd y hy))
    exact (congrArg Prod.fst rank).le.trans bound
  · have bound := base_reweight good (D := d) (lt_of_le_of_lt hj.topologicalKrullDim_le bd)
    exact (congrArg Prod.snd rank).le.trans bound

theorem strat26GeometricCut {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω]
    [∀ n, Algebra (F n) Ω]
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (atlas : ∀ n, ℕ → AtlasFieldDisc (F n) Ω solver)
    (source : ∀ a : wideNode J D, ℕ → Option (SourceCut (F a.2.1)))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)

    (strata : ∀ x (a : wideTables J x), tableGood ⟨x,a⟩ →
      (∃ qs, (⟨⟨x,a⟩,qs⟩ : CutPlan J D) ∈ batch a.1 (layerCoeff F cs f N a.1) ∧
        ∀ v ∈ wideCells J D (x := x) qs a,
          wideTableZero J D F cs f N x v ∨
          (tableGood ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (tableSize ⟨x,v⟩) (tableSize ⟨x,a⟩))) ∨
      ∃ q : EquationCode (baseIndex x ⊕ pointIndex J x),
        (⟨⟨x,a⟩,[q]⟩ : CutPlan J D) ∈ batch a.1 (layerCoeff F cs f N a.1) ∧
        (let A := a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))
         let g := (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod
         IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F a.1) ⧸
           Strat23Support.chartIdeal A g) ∧
         ∃ s : MvPolynomial (baseIndex x) (F a.1),
           decodeEquation (layerCoeff F cs f N a.1) q = MvPolynomial.rename Sum.inl s ∧
           Strat22.chartBaseMap A g s ≠ 0) ∧
        let v : wideTables J x := (a.1,a.2.1,q :: a.2.2)
        ∃ k, ∃ u : wideNode J D, 
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          ∃ i j, ∃ s : SourceCut (F u.2.1), source u i = some s ∧
            Strat26GenericChart (atlas u.2.1 j) s.a s.n ∧
            ∀ t q, nodeResult solver ext large ref refs machine (atlas u.2.1) (source u) t =
              some ⟨s.C.m,.both (patchBase s.C.E) q⟩ →
              ∀ i, seedValid s.C.x s.C.E s.C.rel i = true →
              let stage := seedStage s.a s.n s.C.D s.C.chart s.C.x i
              ∀ val : stage.Valid,
              ∃ (pack : DiagramData J F u) (w : ℕ → ℕ)
                (slots : ∀ j, PrefixSlots (baseIndex u.1) (pointIndex J u.1) j ≃ Fin (w j))
                (chart : ∀ j, Query (F u.2.1) (Fin (w j)))
                (B : SeedAtlas s.a s.n) (width : B.m = w s.n)
                (φ : s.C.R →ₐ[F u.2.1] B.R)
                (overChart : B.chart = AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ s.C.chart),
                let link := seed26PolyQuery s.C B φ overChart width
                Nonempty (Seed26RowsData pack w slots chart s.C i link q cs f N) ∧
                s.a.r ≤ (tableSize ⟨x,a⟩).1 ∧ s.a.d ≤ (tableSize ⟨x,a⟩).2 ∧
                Strat26BranchModel (familyOf pack.first) (stage.realizedBranch val none).val ∧
                ∀ j : Fin s.n, Strat26BranchModel (familyOf (pack.u j.val).node)
                  (stage.realizedBranch val (some j)).val)
    (initial : ∀ x, tableGood (wideStart J (inputChoice J E D x))) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let proj := (
               let data := fun (a : wideNode J D) (t : ℕ × ℕ) => decodeData J F baseEquiv (pointEquiv J e) a t.1
               letI := wideDecidableEq J D
               letI := wideEncodable J D
               Project19.read (currentTest F z P rep (fun a : wideNode J D => a.2.1) (fun a _ _ t => (data a t).diagram cs f N) (matchTrace (fun a t => ((data a t).first,(data a t).children)) (fun a t => agreesCut (data a t).rank (data a t).outside (nodeResult solver ext large ref refs machine (atlas a.2.1) (source a) t.2)))))
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj (Lift19.read21 J F cs f N e z P rep (D := D))))
    let run := fun n => post (parseCode verify) ((Encodable.decode (α := List ℕ) n).getD []) []
    ∃ n, (∀ x ∈ roots, x ∈ (run n).map Prod.fst) ∧
      (∀ k < n, ¬ (∀ x ∈ roots, x ∈ (run k).map Prod.fst)) ∧
      ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D → ∀ (Y : Type)
      (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y),
      Function.Surjective chart → Finite Y ∧ Nat.card Y ≤
        batchProgramBound (batchRoot (I := I) Sum.inl D) D (run n) := by
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  refine strat26PolyCut F J E D c cs f batch e z P rep solver machine impl ext large ref refs atlas source zero l allI ?_ initial
  intro x a ha
  rcases strata x a ha with small | ⟨q,hq,cut,k,u,br,i,j,s,hs,hd,make⟩
  · exact Or.inl small
  refine Or.inr ⟨q,hq,cut,k,u,br,i,j,s,hs,hd.dominates,?_⟩
  intro t query ok m hm stage val
  obtain ⟨pack,w,slots,chart,B,width,φ,overChart,rows,hr,hf,hb,hc⟩ := make t query ok m hm val
  refine ⟨pack,w,slots,chart,B,width,φ,overChart,rows,hr,hf,?_,?_⟩
  · exact strat26BranchBound F J D cs f batch e pack.first (stage.realizedBranch val none).val hb
  · intro l
    exact strat26BranchBound F J D cs f batch e (pack.u l.val).node
      (stage.realizedBranch val (some l)).val (hc l)
#print axioms strat26BranchBound
#print axioms strat26GeometricCut
end Q473Plus.Effect.FiniteProof
