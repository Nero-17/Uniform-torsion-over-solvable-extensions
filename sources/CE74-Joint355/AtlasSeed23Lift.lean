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

theorem seed23Lift (C : SeedAtlas a n) (i : ℕ)
    (dom : Query K (Fin p)) (graph : Query K (Fin C.m ⊕ Fin p))
    (q : Query K (Fin C.m)) (Z : Set ↥(a.family.powers.W n))
    (spec : ∀ (y : Fin C.m → Ω) z, chartPoint C y z → (holds id q y ↔ z ∉ Z))
    (sub : (seedStage a n C.D C.chart C.x i).V n ⊆ Zᶜ)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (point : ∀ x : Fin p → Ω, holds id dom x → (Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n))
    (isOverBase : ∀ x h, point x h ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (top : ∀ x h, point x h (IsLocalRing.closedPoint Ω) ∈ (seedStage a n C.D C.chart C.x i).V n)
    (read : ∀ x y, holds id graph (Sum.elim y x) ↔ ∃ h : holds id dom x,
      ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x h ∧ ∀ j, v (C.x j) = y j) :
    holds id (totalQuery dom graph) (Empty.elim : Empty → Ω) ∧
    holds id (fibreLeaf 1 graph 1) (Empty.elim : Empty → Ω) ∧
    holds id (outsideQuery graph (.both (patchBase C.E) q)) (Empty.elim : Empty → Ω) := by
  have lift : ∀ x h, ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x h := by
    intro x h
    have hit := top x h
    rw [seedStage_top] at hit
    obtain ⟨v,hv,_⟩ := Payload.patch_factor (a.family.powers.q n ≫ a.family.t)
      C.chart base (point x h) (isOverBase x h) _ hit
    exact ⟨v,hv⟩
  choose v hv using lift
  apply seed23Graph C i dom graph q Z spec sub v
  · intro x h
    rw [hv]
    exact top x h
  intro x y
  rw [read]
  constructor
  · rintro ⟨h,w,hw,he⟩
    have eq : Payload.chartPoint C.chart (v x h) = Payload.chartPoint C.chart w :=
      (hv x h).trans hw.symm
    unfold Payload.chartPoint at eq
    have maps := Spec.map_injective ((cancel_mono C.chart).mp eq)
    refine ⟨h,fun j => ?_⟩
    exact (congrArg (fun t : CommRingCat.of C.R ⟶ CommRingCat.of Ω => t (C.x j)) maps).trans (he j)
  · rintro ⟨h,he⟩
    exact ⟨h,v x h,hv x h,he⟩
#print axioms seed23Lift
end Q473Plus.Effect.FiniteProof.Project19
