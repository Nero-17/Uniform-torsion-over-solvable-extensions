import AtlasSeed24BaseOpen
import AtlasSeed24ProjectionOpen
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19 Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)]
    {a : wideNode J D} {b : Ranked (F a.2.1)} {n : ℕ} (C : SeedAtlas b n)
    (k : ℕ) (width : ℕ → ℕ)
    (slots : ∀ j, PrefixSlots (baseIndex a.1) (pointIndex J a.1) j ≃ Fin (width j))
    (chart : ∀ j, Query (F a.2.1) (Fin (width j)))
    (d : DiagramData J F a) (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
local notation "L" => AlgebraicClosure (F (Prod.fst (Sigma.snd a)))
local notation "emptyRow" => Sum.elim (fun u => DiagramData.baseSlots d (Sum.inl u))
  (fun v : Fin 0 × pointIndex J (Sigma.fst a) => Fin.elim0 (Prod.fst v))

theorem seed25Base {G : ℕ → Type*}
    (underlying : ∀ j, G j → ↥(b.family.powers.W j))
    (coord : ∀ j, G j → Fin (width j) → L)
    (image : ∀ x, holds id (chart 0) x ↔ ∃ t, coord 0 t = x)
    (source : ∀ x : Fin d.n → L,
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      ∃ v, ∀ u, coord 0 v (slots 0 (.inl u)) = x (d.baseSlots (.inl u)))
    (closed : ∀ (x : Fin d.n → L) (v : G 0),
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      (∀ u, coord 0 v (slots 0 (.inl u)) = x (d.baseSlots (.inl u))) →
      (holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots d.E d.G) x ↔
        underlying 0 v ∈ ((seedStage b n C.D C.chart C.x k).V 0)ᶜ)) :
    ∀ x : Fin d.n → L,
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      ∃ z, holds id (chart 0) ((x ∘ emptyRow) ∘ (slots 0).symm) ∧
        seed24RepOpen width underlying coord 0 ((x ∘ emptyRow) ∘ (slots 0).symm) z ∧
        (z ∉ (seedStage b n C.D C.chart C.x k).V 0 →
          holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots d.E d.G) x) := by
  intro x hx
  obtain ⟨v,hv⟩ := source x hx
  have e : coord 0 v = (x ∘ emptyRow) ∘ (slots 0).symm := by
    funext i
    obtain ⟨u,rfl⟩ := (slots 0).surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases u with
    | inl u => exact hv u
    | inr t => exact Fin.elim0 t.1
  exact ⟨underlying 0 v, (image _).mpr ⟨v,e⟩, ⟨v,e,rfl⟩, (closed x v hx hv).mpr⟩

#print axioms seed25Base
end Q473Plus.Effect.FiniteProof.Project19
