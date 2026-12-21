import Q473StrataRecursionI
import AtlasSeed24Child
namespace Q473Plus.Effect.FiniteProof
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Strat22
open Project19 Atlas Atlas.Query IntermediateField Lift19 Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    {w : I → ℕ} (e : ∀ i, J i ≃ Fin (w i))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : WidthKey I D}

local notation "Ready" => Preparation (rootCheck entry (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) (geometricRules proj (read21 J F cs f N e z P rep)))) good rank limit

variable (a : wideTables J x)
variable {L : Type} [Ideal.IsPrime (equationIdeal21 J F cs f N e x a)] [Field L]
    [Algebra (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [IsFractionRing (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L]
def recursionEmbeddingJ {M T : Type} [Field M] [Field T]
    (G : GeometricFamily M) (A : Ranked T) : Prop :=
  Good G ∧ ∃ (u : G.B → A.family.B) (v : G.X → A.family.X),
    Topology.IsInducing u ∧ Topology.IsInducing v ∧
    Set.MapsTo u (closure G.base) A.family.base ∧ Set.MapsTo v G.total A.family.total ∧
    ∀ x, A.family.π (v x) = u (G.π x)

theorem recursionEmbeddingJ.bound {M T : Type} [Field M] [Field T]
    {G : GeometricFamily M} {A : Ranked T} (h : recursionEmbeddingJ G A) :
    ChartBound G A.rank := by
  obtain ⟨g,u,v,hu,hv,b,t,sq⟩ := h
  exact seed24SubfamilyBound G A g u v hu hv b t sq

set_option maxHeartbeats 4000000 in
theorem recursionAttainedJ {C : Type} [Encodable C]
    (diagram : ∀ u : wideNode J D, wideNode J D → List (wideNode J D) → C → Diagram (F u.2.1))
    (trace : wideNode J D → wideNode J D → List (wideNode J D) → C → Bool)
    (decoder : proj = Project19.read (currentTest F z P rep (fun u : wideNode J D => u.2.1) diagram trace)) {K : Type} [Field K] [CharZero K] [Algebra (RingHom.range (baseCoordinates21 J F cs f N e x a)) K] [IsFractionRing (RingHom.range (baseCoordinates21 J F cs f N e x a)) K]
    [Algebra K L] [IsScalarTower (RingHom.range (baseCoordinates21 J F cs f N e x a)) K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (goodTable : ∀ u : wideNode J D, Good (Strat23Support.tableFamily J F cs f N u) → good (.inr u))
    (rankTable : ∀ u : wideNode J D, rank (.inr u) = size (Strat23Support.tableFamily J F cs f N u))
    (parent : Good (Strat23Support.tableFamily J F cs f N ⟨x,a⟩))
    (same : limit = rank (.inr ⟨x,a⟩)) : ∃ θ : algebraicClosure K L, K⟮θ⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B ≠ 0 ∧ θ.val * algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) B) = algebraMap (MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) ⧸ (equationIdeal21 J F cs f N e x a)) L (Ideal.Quotient.mk (equationIdeal21 J F cs f N e x a) A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        (good (.inr ⟨x,a.1,b :: a.2.1,a.2.2⟩) →
        Prod.Lex (· < ·) (· < ·) (rank (.inr ⟨x,a.1,b :: a.2.1,a.2.2⟩)) (rank (.inr ⟨x,a⟩)) →
        ∀ (cert : C) (base : wideNode J D) (fibres : List (wideNode J D)),
          trace ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ base fibres cert = true →
          (diagram ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ base fibres cert).tests.Valid fibres.length →
          ∃ source : Ranked (F a.1),
          source.family = Strat23Support.tableFamily J F cs f N ⟨x,a⟩ ∧ AtlasLocal source ∧
          source.rank = rank (.inr ⟨x,a⟩) ∧
          ∀ (n : ℕ) (stage : Stage source n) (valid : stage.Valid),
          recursionEmbeddingJ (Strat23Support.tableFamily J F cs f N base)
            (stage.realizedBranch valid none).val →
          (∀ y ∈ fibres, ∃ i : Fin n, recursionEmbeddingJ (Strat23Support.tableFamily J F cs f N y)
            (stage.realizedBranch valid (some i)).val) →
          Ready (.inr ⟨x,a⟩)) := by
  obtain ⟨θ,gen,A,B,b,nz,rel,den,rest⟩ :=
    recursionStageI (F := F) (J := J) (D := D) (cs := cs) (f := f) (N := N)
      (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep) (e := e) (proj := proj)
      (entry := entry) (good := good) (rank := rank) (limit := limit)
      (a := a) (K := K) (L := L) diagram trace decoder hc goodTable rankTable same
  refine ⟨θ,gen,A,B,b,nz,rel,den,?_⟩
  obtain ⟨t,he,ho,join⟩ := rest
  refine ⟨t,he,ho,?_⟩
  intro ok drop cert base fibres tr check
  obtain ⟨source,eq,locality,rs⟩ := Strat23Support.table_attained J F cs f N ⟨x,a⟩ parent
  have sameRank := rs.trans (rankTable ⟨x,a⟩).symm
  refine ⟨source,eq,locality,sameRank,?_⟩
  intro n stage valid first children
  refine join ok drop cert base fibres tr check source n stage valid
    (congrArg Prod.fst sameRank).le (congrArg Prod.snd sameRank).le first.bound ?_
  intro y hy
  obtain ⟨i,emb⟩ := children y hy
  exact ⟨i,emb.bound⟩
#print axioms recursionAttainedJ
end Q473Plus.Effect.FiniteProof