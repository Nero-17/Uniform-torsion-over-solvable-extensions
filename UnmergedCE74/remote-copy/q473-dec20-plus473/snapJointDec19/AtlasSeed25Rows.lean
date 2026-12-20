import AtlasSeed24RowsOpen
import AtlasSeed24Prior

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open Extend19 CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 6500000
set_option Elab.async true
set_option maxRecDepth 12000
variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)] {a : wideNode J D}
    (z : DiagramData J F a)
    (w : ℕ → ℕ)
    (slots : ∀ j, PrefixSlots (baseIndex a.1) (pointIndex J a.1) j ≃ Fin (w j))
    (chart : ∀ j, Query (F a.2.1) (Fin (w j)))
    {b : Ranked (F a.2.1)} {n : ℕ} (C : SeedAtlas b n) (i : ℕ)
    (link : Query (F a.2.1) (Fin C.m ⊕ Fin (w n))) (q : Query (F a.2.1) (Fin C.m))
variable {G : ℕ → Type*} (forget : ∀ j, G (j+1) → G j)
    (underlying : ∀ j, G j → ↥(b.family.powers.W j))
    (coord : ∀ j, G j → Fin (w j) → (AlgebraicClosure (F a.2.1)))

#check seed24RowsOpen
#check seed24Prior
theorem seed25Rows (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    (image : ∀ j x, holds id (chart j) x ↔ ∃ t, coord j t = x)
    (base : ∀ j u k, coord j (forget j u) (slots j (.inl k)) =
      coord (j+1) u (slots (j+1) (.inl k)))
    (tail : ∀ j u (k : Fin j) r, coord j (forget j u) (slots j (.inr (k,r))) =
      coord (j+1) u (slots (j+1) (.inr (k.succ,r))))
    (initial : ∀ x t, holds id (chart n) x → (∃ v, coord n v = x ∧ underlying n v = t) →
      (holds id (seed23Domain C i link) x ↔ t ∈ (seedStage b n C.D C.chart C.x i).V n))
    (sound : ∀ j x t, holds id (chart j) x → (∃ v, coord j v = x ∧ underlying j v = t) →
      ∀ y, x = y ∘ seed23Forget w slots j → holds id (chart (j+1)) y →
        ∃ u, (∃ v, coord (j+1) v = y ∧ underlying (j+1) v = u) ∧ b.family.powers.p j u = t)
    (lift : ∀ j < n, ∀ x t, holds id (chart j) x → (∃ v, coord j v = x ∧ underlying j v = t) →
      (∃ u, u ∈ (seedStage b n C.D C.chart C.x i).V (j+1) ∧ b.family.powers.p j u = t) →
      ∃ y u, holds id (seed23Edge (K := F a.2.1) w slots j) (Sum.elim y x) ∧
        holds id (chart (j+1)) y ∧ (∃ v, coord (j+1) v = y ∧ underlying (j+1) v = u) ∧ b.family.powers.p j u = t ∧
        u ∈ (seedStage b n C.D C.chart C.x i).V (j+1))
    (restricts : ∀ j < n, ∀ x : Fin (z.width j) → (AlgebraicClosure (F a.2.1)),
      holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).child x →
      holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).source x)
    (extendChart : ∀ j < n, ∀ x : Fin (z.width j) → (AlgebraicClosure (F a.2.1)),
      holds id (chart j) ((x ∘ (fun t => z.layout j (.inl t))) ∘ (slots j).symm) →
      holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).source x →
      holds id (chart (j+1)) ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm))
    (closedFibre : ∀ j < n, ∀ x : Fin (z.width j) → (AlgebraicClosure (F a.2.1)), ∀ u,
      (∃ v, coord (j+1) v = ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm) ∧ underlying (j+1) v = u) →
      b.family.powers.p j u ∈ (seedStage b n C.D C.chart C.x i).V j →
      holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).source x →
      (holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).child x ↔
        u ∉ (seedStage b n C.D C.chart C.x i).V (j+1))) :
    ∀ j < n, holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).fwd (Empty.elim : Empty → (AlgebraicClosure (F a.2.1))) ∧
      holds id (((orderedSeed23 z w slots chart (seed23Edge w slots) n (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase (SeedAtlas.E C)) q)).diagram cs f N).rows j).bwd (Empty.elim : Empty → (AlgebraicClosure (F a.2.1))) :=
  seed24RowsOpen (I := I) (J := J) (D := D) (F := F) (a := a) (b := b) (n := n)
    z w slots chart C i link q cs f N
    (fun j x t => ∃ v, coord j v = x ∧ underlying j v = t) initial sound lift
    (seed24Prior (K := F a.2.1) (Ω := (AlgebraicClosure (F a.2.1))) (β := baseIndex a.1)
      (ι := pointIndex J a.1) (W := fun k => ↥(b.family.powers.W k)) (G := G)
      w slots chart forget underlying coord (n := n) (seed23Domain C i link)
      image base tail)
    restricts extendChart closedFibre


#check seed25Rows
end Q473Plus.Effect.FiniteProof.Project19
#print axioms Q473Plus.Effect.FiniteProof.Project19.seed25Rows
