import AtlasSeed23Terminal
import AtlasSeed23Edge
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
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

theorem seed23Verified (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    (Z : Set ↥(b.family.powers.W n))
    (spec : ∀ (y : Fin C.m → L) t, chartPoint C y t → (holds id q y ↔ t ∉ Z))
    (sub : (seedStage b n C.D C.chart C.x i).V n ⊆ Zᶜ)
    (single : ∀ (x : Fin (w n) → L) y t, holds id link (Sum.elim y x) →
       holds id link (Sum.elim t x) → y = t)
    (base : holds id ((d).diagram cs f N).base (Empty.elim : Empty → L))
    (rows : ∀ j < n, holds id (((d).diagram cs f N).rows j).fwd (Empty.elim : Empty → L) ∧
      holds id (((d).diagram cs f N).rows j).bwd (Empty.elim : Empty → L)) :
    ((d).diagram cs f N).tests.Valid (d).children.length := by
  have ht := seed23Terminal C i link q Z spec sub single
  have len : (d).children.length = n := by
    simp only [DiagramData.children,orderedSeed23,List.length_map,List.length_range]
  rw [len]
  refine ⟨base,rows,?_,ht.2⟩
  have same := (orderedSeed23_table z w slots chart (seed23Edge w slots) n
    (seed23Domain C i link) (seed23LinkGraph C i link) (.both (patchBase C.E) q) cs f N).2.2.2
  have h := ht.1
  change holds id (totalQuery ((d).diagram cs f N).dom (seed23LinkGraph C i link))
    (Empty.elim : Empty → L)
  rw [totalQuery,holds] at h ⊢
  intro x
  specialize h x
  rw [holds,holds_rename] at h ⊢
  exact fun hx => h ((same x).mp hx)

#print axioms seed23Verified
end Q473Plus.Effect.FiniteProof.Project19
