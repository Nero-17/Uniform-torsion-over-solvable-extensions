import Y08
import Z04
import W08
import W09
import P08
import U04ActualChild
import G64Avoid
import Q473SamplesAvoidSeed
import Q473SamplesStageOrdered
import Positive
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_seed_checked_samples_Z08 (C : SeedAtlas a n)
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
    (ext : NormalizedExtension)
    {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {dParam r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin dParam))
    (tag : Option (Fin n) → α) :

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      (∀ N : ℕ, i < N → i ∈ (Finset.range N).filter
        (fun k => seedValid C.x C.E C.rel k = true)) ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
      ∀ (coordinates : ∀ e : Option (Fin n),
        let child := (s.actualLabels h (some e)).family
        ∀ base : Spec (CommRingCat.of K) ⟶ child.B, child.valid base →
          ∃ (x : Fin dParam → Ω) (v : child.points base → Fin r → Ω),
            (∀ y z, (∀ t, v y t = v z t) → y = z) ∧
            ∀ y, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v y) x))
        (forest : ∀ e, SeedChartTree one solve chart (tag e)),
        let cost := fun e => (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
          (tag e) (forest e).derives).val
        ∀ m, a.family.occurs m → ∀ (pool : Finset (Fin m)) (l : ℕ),
          ∃ e : Option (Fin n),
            let child := (s.actualLabels h (some e)).family
            ∃ base, child.valid base ∧
            ∃ emb : Fin m ↪ child.points base,
            ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points base),
              (∀ x t, samples x t = emb (x t).val) ∧
              (∃ (x : Fin dParam → Ω) (v : child.points base → Fin r → Ω)
                (encoded : (Fin l → ↥pool) ↪ (Fin l → Fin r → Ω)),
                (∀ y t, encoded y t = v (samples y t)) ∧
                ∀ y t, Atlas.Query.holds c (chart (tag e)) (Sum.elim (encoded y t) x)) ∧
              Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
              cost e ^ l ≤ (max (Finset.univ.sup fun k => cost (some k)) (cost none)) ^ l) := by
  obtain ⟨A,ring,dom,alg,jj,imm,receipt,base,op,ne,avoidU,i,test,seen,h,sub,run⟩ :=
    positive_seed_actual_samples_Y08 C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨A,ring,dom,alg,jj,imm,receipt,base,op,ne,avoidU,i,test,seen,h,sub,?_⟩
  intro coordinates forest cost m hm pool l
  have checked := Stage.z04_checked_labels (seedStage a n C.D C.chart C.x i)
    h c one ho solve hs chart tag coordinates forest
  obtain ⟨e,b,hb,emb,samples,eq,le,top⟩ := run cost checked m hm pool l
  obtain ⟨x,v,sep,hit⟩ := coordinates e b hb
  refine ⟨e,b,hb,emb,samples,eq,⟨x,v,⟨fun y t => v (samples y t),?_⟩,
    fun _ _ => rfl,fun y t => hit (samples y t)⟩,le,top⟩
  intro y z heq
  apply samples.injective
  funext t
  exact sep _ _ (fun u => congrFun (congrFun heq t) u)

#print axioms positive_seed_checked_samples_Z08
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
