import CommonRationalTransfer
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Field Ω] [Algebra K Ω]
  [IsAlgClosed Ω] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)

theorem rationalSeedAvoid
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (q : Query K (Fin C.m)) (Z : Set ↥(a.family.powers.W n))
    (holdsQ : ∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∉ Z))
    (cover : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∈ Z)
    (x : Fin C.m → K) :
    ¬ Atlas.Query.holds id (.both (patchBase C.E) q) (algebraMap K (AlgebraicClosure K) ∘ x) := by
  intro hx
  have ha := (rationalTransfer (Ω := AlgebraicClosure K) Ω (.both (patchBase C.E) q) x).mp hx
  rw [Atlas.Query.holds] at ha
  have hE : ∀ p ∈ C.E, chartExpression x p = 0 := by
    intro p hp
    apply (algebraMap K Ω).injective
    rw [map_zero]
    change Algebra.ofId K Ω (chartExpression x p) = 0
    rw [expression_map]
    exact (patchBase_spec _ _).mp ha.1 p hp
  obtain ⟨v,hv⟩ := (patch_points C.x C.full C.E C.rel x).mp hE
  let z := Payload.chartPoint C.chart v
  have hz : z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ :=
    rational_patch _ _ base v
  apply (holdsQ _ (z (IsLocalRing.closedPoint K)) ?_).mp ha.2 (cover z hz)
  refine ⟨(Algebra.ofId K Ω).comp v,?_,?_⟩
  · intro i
    rw [AlgHom.comp_apply,hv]
    rfl
  · change (Payload.chartPoint C.chart ((Algebra.ofId K Ω).comp v)) _ = _
    rw [← chart_base]
    exact congrArg (fun p => z p) (Subsingleton.elim ((Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (IsLocalRing.closedPoint Ω)) (IsLocalRing.closedPoint K))
#print axioms rationalSeedAvoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
