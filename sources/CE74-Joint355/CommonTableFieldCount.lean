import CommonStageTableDrops
import CommonStagedFieldCount
import CommonNodeStage
import CommonNodeFieldCount
import CommonNodeResult
import CommonDecodedFieldCount
import CommonDecodeData
import CommonCutFieldCount
import CommonCutTrace
import CommonPlannedFieldCount
import CommonPackedRational
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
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
local notation "tableGood" => (fun y : wideNode J D => Good (familyOf y))
local notation "tableSize" => (fun y : wideNode J D => size (familyOf y))
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 5200
theorem tableFieldCount {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω]
    [∀ n, Algebra (F n) Ω]
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (atlas : ∀ n, ℕ → AtlasFieldDisc (F n) Ω solver)
    (source : ∀ a : wideNode J D, ℕ → Option (SourceCut (F a.2.1)))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)

    (strata : ∀ x (a : wideTables J x), tableGood ⟨x,a⟩ →
      ∃ qs, (⟨⟨x,a⟩,qs⟩ : CutPlan J D) ∈ batch a.1 (layerCoeff F cs f N a.1) ∧ ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (tableGood ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (tableSize ⟨x,v⟩) (tableSize ⟨x,a⟩)) ∨
        ∃ k, ∃ u : wideNode J D, 
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          ∃ i j, ∃ s : SourceCut (F u.2.1), source u i = some s ∧
            (atlas u.2.1 j).dominates s.a s.n ∧
            ∀ t q, nodeResult solver ext large ref refs machine (atlas u.2.1) (source u) t =
              some ⟨s.C.m,.both (patchBase s.C.E) q⟩ →
              ∀ i, seedValid s.C.x s.C.E s.C.rel i = true →
              let stage := seedStage s.a s.n s.C.D s.C.chart s.C.x i
              ∀ val : stage.Valid,
              (∀ (y : Fin s.C.m → Ω) z, chartPoint s.C y z → z ∈ stage.V s.n → holds id q y) →
              ∃ w : DiagramData J F u,
                (⟨w.rank,w.outside⟩ : CutResult (F u.2.1)) = ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧
                (w.diagram cs f N).tests.Valid w.children.length ∧
                s.a.r ≤ (tableSize ⟨x,a⟩).1 ∧ s.a.d ≤ (tableSize ⟨x,a⟩).2 ∧
                ChartBound (familyOf w.first) (stage.realizedBranch val none).val.rank ∧
                ∀ y ∈ w.children, ∃ j : Fin s.n, ChartBound (familyOf y) (stage.realizedBranch val (some j)).val.rank)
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
  refine stagedFieldCount F J E D c cs f batch e z P rep solver machine impl ext large ref refs atlas source zero l allI tableGood tableSize ?_ initial
  intro x a ha
  obtain ⟨qs,hqs,h⟩ := strata x a ha
  refine ⟨qs,hqs,?_⟩
  intro v hv
  rcases h v hv with hz | hl | ⟨k,u,br,i,j,s,hs,hd,make⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hl)
  refine Or.inr (Or.inr ⟨k,u,br,i,j,s,hs,hd,?_⟩)
  intro t q ok hq
  obtain ⟨U,_,_,sem,m,hm,sub,val,_,_⟩ := hq
  let stage := seedStage s.a s.n s.C.D s.C.chart s.C.x m
  obtain ⟨w,eq,valid,ar,ad,hb,hf⟩ := make t q ok m hm val (fun y z hy hz => (sem y z hy).mpr (sub hz))
  refine ⟨w,eq,valid,?_⟩
  obtain ⟨g,ir,idim⟩ := hb.minimal
  obtain ⟨eqr,bd,fd⟩ := stage.separateDrops val
  refine ⟨g,ir.trans (eqr.le.trans ar),lt_of_le_of_lt idim (lt_of_lt_of_le bd ad),?_⟩
  intro y hy
  obtain ⟨l,hl⟩ := hf y hy
  obtain ⟨g',ir',_⟩ := hl.minimal
  exact ⟨g',lt_of_le_of_lt ir' (lt_of_lt_of_le (fd l) ar)⟩
#print axioms tableFieldCount
end Q473Plus.Effect.FiniteProof
