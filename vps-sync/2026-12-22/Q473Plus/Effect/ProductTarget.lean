import Q473Plus.Effect.TargetStage
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K]

theorem product_projection (a : Ranked K)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K))
    (g : a.family.X ⟶ T) (cart : IsPullback g a.family.π t a.family.t)
    (b : Spec (CommRingCat.of K) ⟶ a.family.B) (hb : b ≫ a.family.t = 𝟙 _) :
    ∃ j : a.family.powers.W 1 ⟶ pullback (a.family.powers.q 1 ≫ a.family.t) (𝟙 _),
      IsOpenImmersion j ∧ IsDominant (a.family.powers.j 0 ≫ g) ∧
      (a.family.powers.j 0 ≫ g) ≫ t = j ≫ pullback.snd _ (𝟙 _) := by
  let r := a.family.powers.q 1 ≫ a.family.t
  let j := inv (pullback.fst r (𝟙 _))
  have hj : j ≫ pullback.snd r (𝟙 _) = r := by
    rw [← Category.comp_id (pullback.snd r (𝟙 _)), ← pullback.condition, ← Category.assoc]
    simp [j]
  have h1 : IsIso (a.family.powers.j 0) := by
    change IsIso (pullback.snd (𝟙 a.family.B) a.family.π)
    infer_instance
  let s := cart.lift (𝟙 T) (t ≫ b) (by simp [hb])
  have hs : s ≫ g = 𝟙 T := cart.lift_fst _ _ _
  have hg : IsDominant g := by
    rw [isDominant_iff]
    apply Function.Surjective.denseRange
    intro x
    exact ⟨s x, by rw [← Scheme.Hom.comp_apply, hs]; rfl⟩
  refine ⟨j, inferInstance, inferInstance, ?_⟩
  rw [hj, Category.assoc, cart.w, ← Category.assoc, ← (a.family.powers.cart 0).w]
  rfl
#print axioms product_projection

open ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
theorem product_target_stage [NumberField K] [Encodable K] [DecidableEq K] (a : Ranked K) (C : SeedAtlas a 1)
    {I : Type} [Fintype I] {T : Scheme.{0}} [IsIntegral T]
    (t : T ⟶ Spec (CommRingCat.of K)) (u : a.family.X ⟶ T)
    (cart : IsPullback u a.family.π t a.family.t)
    (b : Spec (CommRingCat.of K) ⟶ a.family.B) (hb : b ≫ a.family.t = 𝟙 _)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a 1 C.D C.chart C.x i
      ∃ h : s.Valid,
      let Q : Ranked K → Prop := fun _ => True
      let c : Candidate (Subtype Q) := Candidate.projection 1 ⟨(s.realizedBranch h none).val,trivial⟩
        (fun j => ⟨(s.realizedBranch h (some j)).val,trivial⟩)
      realizedStep Q ⟨a,trivial⟩ c ∧ Candidate.decreases (measure Q) ⟨a,trivial⟩ c = true := by
  obtain ⟨j,hj,hp,hc⟩ := product_projection a t u cart b hb
  exact target_stage a 1 C (𝟙 _) j (a.family.powers.j 0 ≫ u) t hc g empty solvers
    citations hd dimension general ext
#print axioms product_target_stage
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
