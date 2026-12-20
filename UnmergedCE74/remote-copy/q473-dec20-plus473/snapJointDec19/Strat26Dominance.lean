import Strat26OpenCut
import Q473Plus.Effect.CandidateDominance
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Atlas
open Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] AtlasFieldDisc.fieldL AtlasFieldDisc.extensions
set_option backward.isDefEq.respectTransparency false
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}

inductive Strat26GenericChart (D : AtlasFieldDisc K Ω solver) (a : Ranked K) (n : ℕ) : Prop where
  | chart {q : ℕ} {X : Scheme.{0}} [IsIntegral X]
      (π : X ⟶ Spec (CommRingCat.of D.L)) (g : X ⟶ projective (Fin q))
      [IsClosedImmersion (prod.lift π g)] [Smooth π] [IsProper π] [GeometricallyIrreducible π]
      (B : X.Modules) (dim : ℕ) (can : fixedCanonical π B)
      (dimension : topologicalKrullDim X = dim) (hd : 0 < dim) (ratio : ratioDimension π B = dim)
      (e : Spec (CommRingCat.of D.L) ⟶ Spec (CommRingCat.of K))
      (he : e = Spec.map (CommRingCat.ofHom (algebraMap K D.L)))
      [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) e)]
      {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra D.L A] [Algebra D.L R]
      (j : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) e)
      [IsOpenImmersion j] [Nonempty (Spec (CommRingCat.of R))]
      (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
      (σ : A →ₐ[D.L] R) {T : Type} [Field T] [Algebra A T] [FaithfulSMul A T]
      (η : R →+* T) (lift : ∀ b, η (σ b) = algebraMap A T b)
      (compat : (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ i) ≫ π = j ≫ pullback.snd _ e) :
      Strat26GenericChart D a n

theorem Strat26GenericChart.dominates {D : AtlasFieldDisc K Ω solver} {a : Ranked K} {n : ℕ}
    (h : Strat26GenericChart D a n) : D.dominates a n := by
  cases h with
  | @chart q X integ π g cl sm pr gi B dim can dimension hd ratio e he irr A R ra da rr aa ar j op ne i oi σ T ft at' faith η lift compat =>
    refine ⟨q,X,integ,π,g,cl,sm,pr,gi,B,dim,can,dimension,hd,ratio,e,he,irr,
      Spec (CommRingCat.of R),ne,j,Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ i,op,?_,compat⟩
    apply (candidate_dominant_iff i σ.toRingHom).mpr
    intro b c eq
    apply FaithfulSMul.algebraMap_injective A T
    rw [← lift, ← lift]
    exact congrArg η eq
end Q473Plus.Effect.FiniteProof

set_option backward.isDefEq.respectTransparency false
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
theorem strat26Dominance {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω]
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
  refine strat26OpenCut F J E D c cs f batch e z P rep solver machine impl ext large ref refs atlas source zero l allI ?_ initial
  intro x a ha
  rcases strata x a ha with h | ⟨q,hq,cut,k,u,hu,i,j,s,hs,chart,tail⟩
  · exact Or.inl h
  exact Or.inr ⟨q,hq,cut,k,u,hu,i,j,s,hs,chart.dominates,tail⟩
#print axioms strat26Dominance
end Q473Plus.Effect.FiniteProof

