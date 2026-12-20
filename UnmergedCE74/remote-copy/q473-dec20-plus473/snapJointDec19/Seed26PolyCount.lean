import Seed26RowsJoin
import MonoModelPolyMap
import MonoModelCharts

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n)
    (φ : C.R →ₐ[K] B.R)
    (overChart : B.chart = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)

noncomputable def seed26PolyQuery {p : ℕ} (width : B.m = p) :
    Query K (Fin C.m ⊕ Fin p) :=
  width ▸ monoModelChartLink C B (Classical.choose (monoModelPolyMap C B φ overChart))

theorem seed26PolyInput {p : ℕ} (width : B.m = p) (Ω : Type) [Field Ω] [Algebra K Ω] :
    (∀ (x : Fin p → Ω) y, holds id (seed26PolyQuery C B φ overChart width) (Sum.elim y x) →
      holds id (patchBase C.E) y) ∧
    ∃ b : Fin p → B.R, Algebra.adjoin K (Set.range b) = ⊤ ∧
      ∀ (x : Fin p → Ω) (v : C.R →ₐ[K] Ω),
        holds id (seed26PolyQuery C B φ overChart width) (Sum.elim (fun j => v (C.x j)) x) →
        ∃ r : B.R →ₐ[K] Ω, (∀ j, r (b j) = x j) ∧
          Payload.chartPoint C.chart v = Payload.chartPoint B.chart r := by
  subst p
  let link := Classical.choose (monoModelPolyMap C B φ overChart)
  have spec := Classical.choose_spec (monoModelPolyMap C B φ overChart)
  refine ⟨fun x y h => ((monoModelChartLink_spec C B link x y).mp h).1,B.x,B.full,?_⟩
  intro x v h
  have hx := ((monoModelChartLink_spec C B link x _).mp h).2.1
  obtain ⟨r,hr⟩ := (Payload.patch_points B.x B.full B.E B.rel x).mp
    ((patchBase_spec _ _).mp hx)
  refine ⟨r,hr,(monoModelChartEquations C B link (spec Ω) r v).mp ?_⟩
  rw [show (fun j => r (B.x j)) = x from funext hr]
  exact h

#print axioms seed26PolyInput
end Q473Plus.Effect.FiniteProof.Project19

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
theorem seed26PolyCount {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω]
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
              ∃ (pack : DiagramData J F u) (w : ℕ → ℕ)
                (slots : ∀ j, PrefixSlots (baseIndex u.1) (pointIndex J u.1) j ≃ Fin (w j))
                (chart : ∀ j, Query (F u.2.1) (Fin (w j)))
                (B : SeedAtlas s.a s.n) (width : B.m = w s.n)
                (φ : s.C.R →ₐ[F u.2.1] B.R)
                (overChart : B.chart = AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ s.C.chart),
                let link := seed26PolyQuery s.C B φ overChart width
                Nonempty (Seed26RowsData pack w slots chart s.C i link q cs f N) ∧
                s.a.r ≤ (tableSize ⟨x,a⟩).1 ∧ s.a.d ≤ (tableSize ⟨x,a⟩).2 ∧
                ChartBound (familyOf pack.first) (stage.realizedBranch val none).val.rank ∧
                ∀ j : Fin s.n, ChartBound (familyOf (pack.u j.val).node)
                  (stage.realizedBranch val (some j)).val.rank)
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
  refine seed26RowsJoin F J E D c cs f batch e z P rep solver machine impl ext large ref refs atlas source zero l allI ?_ initial
  intro x a ha
  obtain ⟨qs,hqs,h⟩ := strata x a ha
  refine ⟨qs,hqs,?_⟩
  intro v hv
  rcases h v hv with hz | hl | ⟨k,u,br,i,j,s,hs,hd,make⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hl)
  refine Or.inr (Or.inr ⟨k,u,br,i,j,s,hs,hd,?_⟩)
  intro t q ok m hm stage val
  obtain ⟨pack,w,slots,chart,B,width,φ,overChart,rows,hr,hf,hb,hc⟩ := make t q ok m hm val
  obtain ⟨base,b,full,matchChart⟩ := seed26PolyInput s.C B φ overChart width Ω
  exact ⟨pack,w,slots,chart,seed26PolyQuery s.C B φ overChart width,
    ⟨B.R,B.ringR,B.alg,b,full,B.chart,base,matchChart⟩,rows,hr,hf,hb,hc⟩

#print axioms seed26PolyCount
end Q473Plus.Effect.FiniteProof
