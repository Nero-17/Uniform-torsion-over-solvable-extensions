import AtlasSeed23Verified
import AtlasSeed24PrefixOpen

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open Extend19 CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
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

theorem seed24RowsOpen (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    (point : ∀ j, (Fin (w j) → L) → ↥(b.family.powers.W j) → Prop)
    (initial : ∀ x t, holds id (chart n) x → point n x t →
      (holds id (seed23Domain C i link) x ↔ t ∈ (seedStage b n C.D C.chart C.x i).V n))
    (sound : ∀ j x t, holds id (chart j) x → point j x t →
      ∀ y, x = y ∘ seed23Forget w slots j → holds id (chart (j+1)) y →
        ∃ u, point (j+1) y u ∧ b.family.powers.p j u = t)
    (lift : ∀ j < n, ∀ x t, holds id (chart j) x → point j x t →
      (∃ u, u ∈ (seedStage b n C.D C.chart C.x i).V (j+1) ∧ b.family.powers.p j u = t) →
      ∃ y u, holds id (seed23Edge (K := F a.2.1) w slots j) (Sum.elim y x) ∧
        holds id (chart (j+1)) y ∧ point (j+1) y u ∧ b.family.powers.p j u = t ∧
        u ∈ (seedStage b n C.D C.chart C.x i).V (j+1))
    (priorChart : ∀ j < n, ∀ x : PrefixSlots (baseIndex a.1) (pointIndex J a.1) j → L,
      holds id ((d).q j) x → holds id (chart j) (x ∘ (slots j).symm) ∧
        ∃ t, point j (x ∘ (slots j).symm) t)
    (restricts : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (((d).diagram cs f N).rows j).child x →
      holds id (((d).diagram cs f N).rows j).source x)
    (extendChart : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (chart j) ((x ∘ (fun t => z.layout j (.inl t))) ∘ (slots j).symm) →
      holds id (((d).diagram cs f N).rows j).source x →
      holds id (chart (j+1)) ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm))
    (closedFibre : ∀ j < n, ∀ x : Fin (z.width j) → L, ∀ u,
      point (j+1) ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm) u →
      b.family.powers.p j u ∈ (seedStage b n C.D C.chart C.x i).V j →
      holds id (((d).diagram cs f N).rows j).source x →
      (holds id (((d).diagram cs f N).rows j).child x ↔
        u ∉ (seedStage b n C.D C.chart C.x i).V (j+1))) :
    ∀ j < n, holds id (((d).diagram cs f N).rows j).fwd (Empty.elim : Empty → L) ∧
      holds id (((d).diagram cs f N).rows j).bwd (Empty.elim : Empty → L) := by
  have read := seed24PrefixOpen_spec C i w slots chart (seed23Edge w slots)
    (seed23Domain C i link) point initial
    (fun j x t h p y e => sound j x t h p y ((seed23Edge_spec w slots j y x).mp e))
    lift
  apply (DiagramData.seed23_rows cs f N (d)).mpr
  intro j hj x hx
  let old := x ∘ (fun t => z.layout j (.inl t))
  let new := x ∘ insertHead (z.layout j)
  obtain ⟨hc,t,ht⟩ := priorChart j hj old hx
  have mem := (read j (Nat.le_of_lt hj) old t hc ht).mp hx
  have edge : old ∘ (slots j).symm =
      (new ∘ (slots (j+1)).symm) ∘ seed23Forget w slots j :=
    (seed23Edge_spec (K := F a.2.1) w slots j _ _).mp
      (seed23Edge_insertHead w slots j (z.layout j) x)
  have step (hs : holds id (((d).diagram cs f N).rows j).source x) :
      holds id (((d).diagram cs f N).rows j).child x ↔ ¬ holds id ((d).q (j+1)) new := by
    have hy := extendChart j hj x hc hs
    obtain ⟨u,hu,he⟩ := sound j _ t hc ht _ edge hy
    have hm : b.family.powers.p j u ∈ (seedStage b n C.D C.chart C.x i).V j :=
      he.symm ▸ mem
    exact (closedFibre j hj x u hu hm hs).trans (not_congr (read (j+1) hj new u hy hu).symm)
  constructor
  · intro h
    have hs := restricts j hj x h
    exact ⟨hs,(step hs).mp h⟩
  · exact fun h => (step h.1).mpr h.2

#print axioms seed24RowsOpen
end Q473Plus.Effect.FiniteProof.Project19
