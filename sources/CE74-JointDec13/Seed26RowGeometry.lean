import Seed26RowsJoin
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
theorem seed26RowGeometry
    (witness : Seed26BaseData C i w slots chart (seed23Edge w slots) (seed23Domain C i link) (d) cs f N)
    (forget : ∀ j, witness.G (j+1) → witness.G j)
    (image : ∀ j x, holds id (chart j) x ↔ ∃ t, witness.coord j t = x)
    (base : ∀ j u k, witness.coord j (forget j u) (slots j (.inl k)) =
      witness.coord (j+1) u (slots (j+1) (.inl k)))
    (tail : ∀ j u (k : Fin j) r, witness.coord j (forget j u) (slots j (.inr (k,r))) =
      witness.coord (j+1) u (slots (j+1) (.inr (k.succ,r))))
    (restricts : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (((d).diagram cs f N).rows j).child x →
      holds id (((d).diagram cs f N).rows j).source x)
    (closedFibre : ∀ j < n, ∀ x : Fin (z.width j) → L, ∀ u,
      (∃ v, witness.coord (j+1) v = ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm) ∧ witness.underlying (j+1) v = u) →
      b.family.powers.p j u ∈ (seedStage b n C.D C.chart C.x i).V j →
      holds id (((d).diagram cs f N).rows j).source x →
      (holds id (((d).diagram cs f N).rows j).child x ↔
        u ∉ (seedStage b n C.D C.chart C.x i).V (j+1)))
    (liftHead : ∀ j < n, ∀ (x : Fin (z.width j) → L) (v : witness.G j),
      witness.coord j v = ((x ∘ (fun t => z.layout j (.inl t))) ∘ (slots j).symm) →
      holds id (((d).diagram cs f N).rows j).source x →
      ∃ u : witness.G (j+1), forget j u = v ∧
        ∀ r, witness.coord (j+1) u (slots (j+1) (.inr (0,r))) = x (z.layout j (.inr r))) :
    Nonempty (Seed26RowsData z w slots chart C i link q cs f N) := by
  refine ⟨⟨witness,forget,image,base,tail,restricts,?_,closedFibre⟩⟩
  intro j hj x hx hs
  obtain ⟨v,hv⟩ := (image j _).mp hx
  obtain ⟨u,hu,head⟩ := liftHead j hj x v hv hs
  apply (image (j+1) _).mpr
  refine ⟨u,?_⟩
  have prior (t : PrefixSlots (baseIndex a.1) (pointIndex J a.1) j) :
      witness.coord j (forget j u) (slots j t) = x (z.layout j (.inl t)) := by
    rw [hu,hv]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  funext k
  obtain ⟨t,rfl⟩ := (slots (j+1)).surjective k
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases t with k | ⟨k,r⟩
  · exact (base j u k).symm.trans (prior (.inl k))
  · cases k using Fin.cases with
    | zero => exact head r
    | succ k =>
      simpa [insertHead] using
        (tail j u k r).symm.trans (prior (.inr (k,r)))

#print axioms seed26RowGeometry
end Q473Plus.Effect.FiniteProof.Project19
