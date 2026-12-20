import AtlasSeed23Link
import AtlasSeed23Graph
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1200000
variable {K Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n p : ℕ}

theorem seed23Terminal (C : SeedAtlas a n) (i : ℕ)
    (link : Query K (Fin C.m ⊕ Fin p))
    (q : Query K (Fin C.m)) (Z : Set ↥(a.family.powers.W n))
    (spec : ∀ (y : Fin C.m → Ω) z, chartPoint C y z → (holds id q y ↔ z ∉ Z))
    (sub : (seedStage a n C.D C.chart C.x i).V n ⊆ Zᶜ)
    (single : ∀ (x : Fin p → Ω) y z, holds id link (Sum.elim y x) →
       holds id link (Sum.elim z x) → y = z) :
    holds id (totalQuery (seed23Domain C i link) (seed23LinkGraph C i link))
      (Empty.elim : Empty → Ω) ∧
    holds id (fibreLeaf 1 (seed23LinkGraph C i link) 1) (Empty.elim : Empty → Ω) ∧
    holds id (outsideQuery (seed23LinkGraph C i link) (.both (patchBase C.E) q))
      (Empty.elim : Empty → Ω) := by
  have witness := fun (x : Fin p → Ω) (h : holds id (seed23Domain C i link) x) =>
    (seed23Domain_spec C i link x).mp h
  choose v hv using witness
  apply seed23Graph C i (seed23Domain C i link) (seed23LinkGraph C i link)
    q Z spec sub v (fun x h => (hv x h).2)
  intro x y
  rw [seed23LinkGraph,holds,holds_rename]
  constructor
  · intro h
    exact ⟨h.1,congrFun (single x _ _ (hv x h.1).1 h.2)⟩
  · rintro ⟨h,hy⟩
    refine ⟨h,?_⟩
    have eq : (fun j => v x h (C.x j)) = y := funext hy
    rw [← eq]
    exact (hv x h).1

#print axioms seed23Terminal
end Q473Plus.Effect.FiniteProof.Project19
