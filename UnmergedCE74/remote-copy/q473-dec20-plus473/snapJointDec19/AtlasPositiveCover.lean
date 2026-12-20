import AtlasOpenCover
import PositiveInduction
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query TopologicalSpace Topology
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 2600000

inductive AtlasPositivePower (a : Ranked K) : Prop where
  | model (n : ℕ) (C : SeedAtlas a n)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim) :
    AtlasPositivePower a

theorem atlasPositiveStep (a : Ranked K) (good : ComplexPromised a)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : AtlasPositivePower a) : ComplexPromisedStep ⟨a,good⟩ := by
  cases model with
  | model n C f j p t compat g empty hd dimension general =>
    obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,ok,h,sub,y,tree,bound⟩ :=
      positive_induction C good ih f j p t compat g empty solvers citations hd dimension general ext
    refine ⟨.finite y,?_⟩
    rintro m ⟨x,hx,⟨e⟩⟩
    apply Represents.finite
    obtain ⟨fin,le⟩ := bound x hx
    exact le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le

theorem atlasPositiveCover (a : Ranked K)
    [NoetherianSpace a.family.B] [CompactSpace a.family.X] [IsLocallyNoetherian a.family.X]
    {D : ℕ} (hd : D < a.d) (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ b : Ranked K, b.r = a.r → b.d = a.d →
      IsIntegral b.family.B → IsIntegral b.family.X → IsAffine b.family.X →
      IsDominant b.family.π → ComplexPromised b → AtlasPositivePower b) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasOpenCover a hd dim good ih
  intro b hr hd' ib ix ax dom gb
  refine atlasPositiveStep b gb ?_ solvers citations ext (model b hr hd' ib ix ax dom gb)
  intro c hc
  have h := c.property
  change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
  rw [hr,hd'] at h
  exact ih ⟨c.val,h⟩ hc

#print axioms atlasPositiveCover
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

