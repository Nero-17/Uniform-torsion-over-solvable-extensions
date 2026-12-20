import AtlasSeed22Actual
import SearchProject19Images
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1200000
variable {K Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n p : ℕ}

theorem seed23Graph (C : SeedAtlas a n) (i : ℕ)
    (dom : Query K (Fin p)) (graph : Query K (Fin C.m ⊕ Fin p))
    (q : Query K (Fin C.m)) (Z : Set ↥(a.family.powers.W n))
    (spec : ∀ (y : Fin C.m → Ω) z, chartPoint C y z → (holds id q y ↔ z ∉ Z))
    (sub : (seedStage a n C.D C.chart C.x i).V n ⊆ Zᶜ)
    (v : ∀ x : Fin p → Ω, holds id dom x → C.R →ₐ[K] Ω)
    (mem : ∀ x h, (Payload.chartPoint C.chart (v x h)) (IsLocalRing.closedPoint Ω) ∈
      (seedStage a n C.D C.chart C.x i).V n)
    (read : ∀ x y, holds id graph (Sum.elim y x) ↔
      ∃ h : holds id dom x, ∀ j, v x h (C.x j) = y j) :
    holds id (totalQuery dom graph) (Empty.elim : Empty → Ω) ∧
    holds id (fibreLeaf 1 graph 1) (Empty.elim : Empty → Ω) ∧
    holds id (outsideQuery graph (.both (patchBase C.E) q)) (Empty.elim : Empty → Ω) := by
  have re : ∀ (x : Fin p → Ω) (y : Fin C.m → Ω),
      (Sum.elim y (Sum.elim x (Empty.elim : Empty → Ω))) ∘
      (Sum.map (id : Fin C.m → Fin C.m) (Sum.inl : Fin p → Fin p ⊕ Empty)) =
      Sum.elim y x := by
    intro x y
    funext j
    cases j <;> rfl
  refine ⟨?_,?_,?_⟩
  · rw [totalQuery, holds]
    intro x
    rw [holds, holds_rename, holds]
    intro h
    refine ⟨fun j => v x h (C.x j), ?_⟩
    rw [holds_rename, re]
    exact (read _ _).mpr ⟨h, fun _ => rfl⟩
  · apply (fibreLeaf_spec id (1 : K) rfl graph 1).mpr
    intro x ys bad
    obtain ⟨h₀,e₀⟩ := (read _ _).mp (bad.1 0)
    obtain ⟨h₁,e₁⟩ := (read _ _).mp (bad.1 1)
    have eq : (0 : Fin 2) = 1 := bad.2 (funext fun j => (e₀ j).symm.trans (e₁ j))
    exact absurd eq (by decide)
  · rw [outsideQuery, holds]
    intro x
    rw [holds]
    intro y
    rw [holds, holds_rename, re, holds_rename]
    intro hy
    obtain ⟨h,e⟩ := (read x y).mp hy
    change holds id (.both (patchBase C.E) q) y
    rw [holds]
    exact ⟨(patchBase_spec _ _).mpr ((Payload.patch_points C.x C.full C.E C.rel y).mpr ⟨v x h,e⟩),
      (spec y _ ⟨v x h,e,rfl⟩).mpr (sub (mem x h))⟩
#print axioms seed23Graph
end Q473Plus.Effect.FiniteProof.Project19
