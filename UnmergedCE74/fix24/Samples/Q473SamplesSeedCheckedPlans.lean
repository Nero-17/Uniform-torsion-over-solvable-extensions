import Q473SamplesCheckedPlans
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry FiniteProof Machine
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_checked_plans (C : SeedAtlas a n)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) ∧
        ∀ {α : Type} [DecidableEq α] [Encodable α]
          (family : α → GeometricFamily K) (tag : Option (Fin n) → α),
          (∀ e, family (tag e) = (s.branch h e).val.family) →
          ∀ parse : ℕ → Option (α × List (Strata α)),
          (∀ l b ps, parse l = some (b,ps) → ∀ k, (family b).occurs k →
            ∃ plan ∈ ps, Q473Plus.Effect.Represents (fun c m => m = 0 ∨ (family c).occurs m) plan k) →
          ∀ cert : ∀ e, ∃ d, Derives (readPlans parse) (tag e,d),
          ∀ m, a.family.occurs m →
            m ≤ Finset.univ.sup (fun e => (FiniteProof.bound (readPlans parse) (tag e) (cert e)).val)) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid⟩ :=
    positive_seed C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro α dec enc family tag realized parse localCheck cert m hm
  exact Stage.checkedPlanChildren (seedStage a n C.D C.chart C.x i) h avoid
    family tag realized parse localCheck cert m hm

#print axioms positive_seed_checked_plans
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

