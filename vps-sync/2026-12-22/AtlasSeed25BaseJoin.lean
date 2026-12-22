import AtlasSeed25Base
import AtlasSeed24PrefixOpen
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
    (edge : ∀ j, Query (F a.2.1) (Fin (width (j+1)) ⊕ Fin (width j)))
    (top : Query (F a.2.1) (Fin (width n)))
    (d : DiagramData J F a) (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
local notation "L" => AlgebraicClosure (F (Prod.fst (Sigma.snd a)))
local notation "emptyRow" => Sum.elim (fun u => DiagramData.baseSlots d (Sum.inl u))
  (fun v : Fin 0 × pointIndex J (Sigma.fst a) => Fin.elim0 (Prod.fst v))

theorem seed25BaseJoin {G : ℕ → Type*}
    (underlying : ∀ j, G j → ↥(b.family.powers.W j))
    (coord : ∀ j, G j → Fin (width j) → L)
    (eq : d.q 0 = seed23Prefix width slots chart edge top 0)
    (initial : ∀ x z, holds id (chart n) x → seed24RepOpen width underlying coord n x z →
      (holds id top x ↔ z ∈ (seedStage b n C.D C.chart C.x k).V n))
    (sound : ∀ j x z, holds id (chart j) x → seed24RepOpen width underlying coord j x z →
      ∀ y, holds id (edge j) (Sum.elim y x) → holds id (chart (j+1)) y →
        ∃ w, seed24RepOpen width underlying coord (j+1) y w ∧ b.family.powers.p j w = z)
    (lift : ∀ j < n, ∀ x z, holds id (chart j) x → seed24RepOpen width underlying coord j x z →
      (∃ w, w ∈ (seedStage b n C.D C.chart C.x k).V (j+1) ∧ b.family.powers.p j w = z) →
        ∃ y t, holds id (edge j) (Sum.elim y x) ∧ holds id (chart (j+1)) y ∧
          seed24RepOpen width underlying coord (j+1) y t ∧ b.family.powers.p j t = z ∧
          t ∈ (seedStage b n C.D C.chart C.x k).V (j+1))
    (image : ∀ x, holds id (chart 0) x ↔ ∃ t, coord 0 t = x)
    (source : ∀ x : Fin d.n → L,
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      ∃ v, ∀ u, coord 0 v (slots 0 (.inl u)) = x (d.baseSlots (.inl u)))
    (closed : ∀ (x : Fin d.n → L) (v : G 0),
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      (∀ u, coord 0 v (slots 0 (.inl u)) = x (d.baseSlots (.inl u))) →
      (holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots d.E d.G) x ↔
        underlying 0 v ∈ ((seedStage b n C.D C.chart C.x k).V 0)ᶜ)) :
    holds id (d.diagram cs f N).base (Empty.elim : Empty → L) := by
  refine seed24BaseOpen C k width slots chart edge top d cs f N eq
    (seed24RepOpen width underlying coord) initial sound lift ?_
  exact seed25Base C k width slots chart d cs f N underlying coord image source closed

#print axioms seed25BaseJoin
end Q473Plus.Effect.FiniteProof.Project19
