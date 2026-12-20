import AtlasSeed24Base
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

theorem seed24BaseOpen
    (eq : d.q 0 = seed23Prefix width slots chart edge top 0)
    (point : ∀ j, (Fin (width j) → L) → ↥(b.family.powers.W j) → Prop)
    (initial : ∀ x z, holds id (chart n) x → point n x z →
      (holds id top x ↔ z ∈ (seedStage b n C.D C.chart C.x k).V n))
    (sound : ∀ j x z, holds id (chart j) x → point j x z →
      ∀ y, holds id (edge j) (Sum.elim y x) → holds id (chart (j+1)) y →
        ∃ w, point (j+1) y w ∧ b.family.powers.p j w = z)
    (lift : ∀ j < n, ∀ x z, holds id (chart j) x → point j x z →
      (∃ w, w ∈ (seedStage b n C.D C.chart C.x k).V (j+1) ∧ b.family.powers.p j w = z) →
        ∃ y t, holds id (edge j) (Sum.elim y x) ∧ holds id (chart (j+1)) y ∧
          point (j+1) y t ∧ b.family.powers.p j t = z ∧
          t ∈ (seedStage b n C.D C.chart C.x k).V (j+1))
    (realize : ∀ x : Fin d.n → L,
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      ∃ z, holds id (chart 0) ((x ∘ emptyRow) ∘ (slots 0).symm) ∧
        point 0 ((x ∘ emptyRow) ∘ (slots 0).symm) z ∧
        (z ∉ (seedStage b n C.D C.chart C.x k).V 0 →
          holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots d.E d.G) x)) :
    holds id (d.diagram cs f N).base (Empty.elim : Empty → L) := by
  apply (seed24Base d cs f N).mpr
  intro x hx hout
  obtain ⟨z, hc, hz, hfirst⟩ := realize x hx
  apply hfirst
  intro hmem
  apply hout
  rw [eq]
  exact (seed24PrefixOpen_spec C k width slots chart edge top point initial sound lift
    0 (Nat.zero_le n) (x ∘ emptyRow) z hc hz).mpr hmem

#print axioms seed24BaseOpen
end Q473Plus.Effect.FiniteProof.Project19
