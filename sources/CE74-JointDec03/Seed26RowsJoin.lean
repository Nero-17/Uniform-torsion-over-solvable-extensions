import CommonSeed26BaseCount
import AtlasSeed25Rows
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open Extend19 CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option maxRecDepth 4096
variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)] {a : wideNode J D}
    (z : DiagramData J F a)
    (w : ℕ → ℕ)
    (slots : ∀ j, PrefixSlots (baseIndex a.1) (pointIndex J a.1) j ≃ Fin (w j))
    (chart : ∀ j, Query (F a.2.1) (Fin (w j)))
    {b : Ranked (F a.2.1)} {n : ℕ} (C : SeedAtlas b n) (i : ℕ)
    (link : Query (F a.2.1) (Fin C.m ⊕ Fin (w n))) (q : Query (F a.2.1) (Fin C.m))
local notation "L" => AlgebraicClosure (F (Prod.fst (Sigma.snd a)))
local notation "d" => orderedSeed23 z w slots chart (seed23Edge w slots) n
    (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)

variable (cs : ∀ j, ℕ → F j) (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
structure Seed26RowsData where
    witness : Seed26BaseData C i w slots chart (seed23Edge w slots) (seed23Domain C i link) (d) cs f N
    forget : ∀ j, witness.G (j+1) → witness.G j
    image : ∀ j x, holds id (chart j) x ↔ ∃ t, witness.coord j t = x
    base : ∀ j u k, witness.coord j (forget j u) (slots j (.inl k)) =
      witness.coord (j+1) u (slots (j+1) (.inl k))
    tail : ∀ j u (k : Fin j) r, witness.coord j (forget j u) (slots j (.inr (k,r))) =
      witness.coord (j+1) u (slots (j+1) (.inr (k.succ,r)))
    restricts : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (((d).diagram cs f N).rows j).child x →
      holds id (((d).diagram cs f N).rows j).source x
    extendChart : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (chart j) ((x ∘ (fun t => z.layout j (.inl t))) ∘ (slots j).symm) →
      holds id (((d).diagram cs f N).rows j).source x →
      holds id (chart (j+1)) ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm)
    closedFibre : ∀ j < n, ∀ x : Fin (z.width j) → L, ∀ u,
      (∃ v, witness.coord (j+1) v = ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm) ∧ witness.underlying (j+1) v = u) →
      b.family.powers.p j u ∈ (seedStage b n C.D C.chart C.x i).V j →
      holds id (((d).diagram cs f N).rows j).source x →
      (holds id (((d).diagram cs f N).rows j).child x ↔
        u ∉ (seedStage b n C.D C.chart C.x i).V (j+1))
end Q473Plus.Effect.FiniteProof.Project19
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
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
theorem seed26RowsJoin {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω]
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
                (link : Query (F u.2.1) (Fin s.C.m ⊕ Fin (w s.n))),
                let obj := orderedSeed23 pack w slots chart (seed23Edge w slots) s.n
                  (seed23Domain s.C i link) (seed23LinkGraph s.C i link) (.both (patchBase s.C.E) q)
                let dia := obj.diagram cs f N
                (∃ (R : Type) (ring : CommRing R) (alg : Algebra (F u.2.1) R)
                    (b : Fin (w s.n) → R),
                  Algebra.adjoin (F u.2.1) (Set.range b) = ⊤ ∧
                  ∃ g : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of R))
                    (s.a.family.powers.W s.n),
                  (∀ (x : Fin (w s.n) → Ω) y, holds id link (Sum.elim y x) →
                    holds id (patchBase s.C.E) y) ∧
                  ∀ (x : Fin (w s.n) → Ω) (v : s.C.R →ₐ[F u.2.1] Ω),
                    holds id link (Sum.elim (fun j => v (s.C.x j)) x) →
                    ∃ r : R →ₐ[F u.2.1] Ω, (∀ j, r (b j) = x j) ∧
                      Payload.chartPoint s.C.chart v = Payload.chartPoint g r) ∧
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
  refine promisedFieldCount F J E D c cs f batch e z P rep solver machine impl ext large ref refs atlas source zero l allI ?_ initial
  intro x a ha
  obtain ⟨qs,hqs,h⟩ := strata x a ha
  refine ⟨qs,hqs,?_⟩
  intro v hv
  rcases h v hv with hz | hl | ⟨k,u,br,i,j,s,hs,hd,make⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hl)
  refine Or.inr (Or.inr ⟨k,u,br,i,j,s,hs,hd,?_⟩)
  intro t q ok m hm stage val cover
  obtain ⟨pack,w,slots,chart,link,h1,h2,hr,hf,hb,hc⟩ := make t q ok m hm val
  obtain ⟨R,ring,alg,b,full,g,base,matchChart⟩ := h1
  have single := seed25Link s.C link b full g base matchChart
  obtain ⟨rows⟩ := h2
  let baseData := rows.witness
  have h3 := seed25Rows pack w slots chart s.C m link q rows.forget baseData.underlying baseData.coord
    cs f N rows.image rows.base rows.tail baseData.initial
    (fun j x t hx ht y eq hy => baseData.sound j x t hx ht y
      ((seed23Edge_spec w slots j y x).mpr eq) hy)
    baseData.lift rows.restricts rows.extendChart rows.closedFibre
  have baseOk := seed25BaseJoin s.C m w slots chart (seed23Edge w slots) (seed23Domain s.C m link) _ cs f N baseData.underlying baseData.coord baseData.eq baseData.initial baseData.sound baseData.lift baseData.image baseData.source baseData.closed
  exact seed24Count pack w slots chart s m link q cs f N (tableSize ⟨x,a⟩)
    val cover single baseOk h3 hr hf hb hc
#print axioms seed26RowsJoin
end Q473Plus.Effect.FiniteProof
