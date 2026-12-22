import Q473Plus.Effect.SeedAtlas
import Q473Plus.Effect.AtlasRankWitness
import Q473Plus.Effect.SmallerPatch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

noncomputable def atlasChild :=
  geometricChild (atlasStage A) (atlasTest A) (atlasStage_sound A)

variable (checks : ∀ a : Subtype (generated root (atlasChild A)),
    Option (ProjectionPacket (generated root (atlasChild A)) ℕ) → ∀ n, ProjectionChecks (generated root (atlasChild A)) a n)

theorem seed_atlas_witness (a : Subtype (generated root (atlasChild A))) (n : ℕ)
    {L I : Type} [Field L] [NumberField L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension)
    (C : SeedAtlas a.val n) (present : A a.val n = some C)
    (view : ∀ u, atlasTest A a.val n u = true →
      (checks a (some (packet root (atlasChild A) a n u)) n).V = (atlasStage A a.val n u).V) :
    ∃ (i : ProjectionPacket (generated root (atlasChild A)) ℕ) (m : ℕ) (x : Smaller (measure (generated root (atlasChild A))) a)
        (y : Fin m → Smaller (measure (generated root (atlasChild A))) a),
        readPacket (generated root (atlasChild A)) a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  refine atlas_rank_witness root (atlasStage A) (atlasTest A) (atlasStage_sound A) checks a n
    f j p t compat g empty solvers citations hd dimension general ext ?_ view
  intro Z _ _ _ U op ne
  refine encoded_subpatch (fun u => (atlasStage A a.val n u).V n) (atlasTest A a.val n)
    C.chart C.dense C.x C.full Encodable.encode ?_ ?_ U op ne
  · intro q
    simp only [atlasStage,present]
    exact (seedStage_encode a.val n C.D C.chart C.x C.E C.rel q).1
  · intro q h
    simp only [atlasStage,present] at h
    simp only [atlasTest,present]
    obtain ⟨read,test⟩ := seedStage_encode a.val n C.D C.chart C.x C.E C.rel q
    rw [test,livePatch_iff C.chart]
    rwa [read] at h
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
