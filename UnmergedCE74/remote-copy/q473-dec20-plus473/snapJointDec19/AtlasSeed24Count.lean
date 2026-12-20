import AtlasSeed24Terminal
import AtlasSeed23Verified
import CommonTableFieldCount
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open Extend19 Leaf19 Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 4100000
variable {I : Type} [DecidableEq I] {J : I → Type} {D : ℕ}
    [∀ j, Finite (J j)] [∀ j, DecidableEq (J j)]
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)] {a : wideNode J D}
    (z : DiagramData J F a)
    (w : ℕ → ℕ)
    (slots : ∀ j, PrefixSlots (baseIndex a.1) (pointIndex J a.1) j ≃ Fin (w j))
    (chart : ∀ j, Query (F a.2.1) (Fin (w j)))
    (s : SourceCut (F a.2.1)) (i : ℕ)
    (link : Query (F a.2.1) (Fin s.C.m ⊕ Fin (w s.n))) (q : Query (F a.2.1) (Fin s.C.m))
local notation "L" => AlgebraicClosure (F (Prod.fst (Sigma.snd a)))
local notation "d" => orderedSeed23 z w slots chart (seed23Edge w slots) (SourceCut.n s)
    (seed23Domain (SourceCut.C s) i link) (seed23LinkGraph (SourceCut.C s) i link)
    (Query.both (patchBase (SeedAtlas.E (SourceCut.C s))) q)

theorem seed24Count {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra (F a.2.1) Ω]
    (cs : ∀ j, ℕ → F j) (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    (p : ℕ × ℕ)
    (val : (seedStage s.a s.n s.C.D s.C.chart s.C.x i).Valid)
    (cover : ∀ (y : Fin s.C.m → Ω) t, chartPoint s.C y t →
      t ∈ (seedStage s.a s.n s.C.D s.C.chart s.C.x i).V s.n → holds id q y)
    (single : ∀ (x : Fin (w s.n) → Ω) y t, holds id link (Sum.elim y x) →
       holds id link (Sum.elim t x) → y = t)
    (base : holds id ((d).diagram cs f N).base (Empty.elim : Empty → L))
    (rows : ∀ j < s.n, holds id (((d).diagram cs f N).rows j).fwd (Empty.elim : Empty → L) ∧
      holds id (((d).diagram cs f N).rows j).bwd (Empty.elim : Empty → L))
    (hr : s.a.r ≤ p.1) (hd : s.a.d ≤ p.2)
    (first : ChartBound (Strat23Support.tableFamily J F cs f N z.first)
      ((seedStage s.a s.n s.C.D s.C.chart s.C.x i).realizedBranch val none).val.rank)
    (child : ∀ j : Fin s.n, ChartBound (Strat23Support.tableFamily J F cs f N (z.u j.val).node)
      ((seedStage s.a s.n s.C.D s.C.chart s.C.x i).realizedBranch val (some j)).val.rank) :
    let stage := seedStage s.a s.n s.C.D s.C.chart s.C.x i
    ∃ u : DiagramData J F a,
      (⟨u.rank,u.outside⟩ : CutResult (F a.2.1)) = ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧
      (u.diagram cs f N).tests.Valid u.children.length ∧
      s.a.r ≤ p.1 ∧ s.a.d ≤ p.2 ∧
      ChartBound (Strat23Support.tableFamily J F cs f N u.first) (stage.realizedBranch val none).val.rank ∧
      ∀ y ∈ u.children, ∃ j : Fin s.n, ChartBound (Strat23Support.tableFamily J F cs f N y)
        (stage.realizedBranch val (some j)).val.rank := by
  intro stage
  refine ⟨d,rfl,?_,hr,hd,first,?_⟩
  · have transfer : ∀ r : Query (F a.2.1) Empty, holds id r (Empty.elim : Empty → Ω) →
        holds id r (Empty.elim : Empty → L) := by
      intro r h
      have e := rationalTransfer (Ω := Ω) L r (Empty.elim : Empty → F a.2.1)
      rw [Subsingleton.elim (algebraMap (F a.2.1) Ω ∘ Empty.elim) (Empty.elim : Empty → Ω),
        Subsingleton.elim (algebraMap (F a.2.1) L ∘ Empty.elim) (Empty.elim : Empty → L)] at e
      exact e.mp h
    have ht := seed24Terminal s.C i link q cover single
    have len : (d).children.length = s.n := by
      simp only [DiagramData.children,orderedSeed23,List.length_map,List.length_range]
    rw [len]
    refine ⟨base,rows,?_,transfer _ ht.2.1,transfer _ ht.2.2⟩
    have same := (orderedSeed23_table z w slots chart (seed23Edge w slots) s.n
      (seed23Domain s.C i link) (seed23LinkGraph s.C i link) (.both (patchBase s.C.E) q) cs f N).2.2.2
    have h := transfer _ ht.1
    change holds id (totalQuery ((d).diagram cs f N).dom (seed23LinkGraph s.C i link))
      (Empty.elim : Empty → L)
    rw [totalQuery,holds] at h ⊢
    intro x
    specialize h x
    rw [holds,holds_rename] at h ⊢
    exact fun hx => h ((same x).mp hx)
  · intro y hy
    change y ∈ (List.range s.n).map (fun j => (z.u j).node) at hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact ⟨⟨j,List.mem_range.mp hj⟩,child ⟨j,List.mem_range.mp hj⟩⟩

#print axioms seed24Count
end Q473Plus.Effect.FiniteProof.Project19
