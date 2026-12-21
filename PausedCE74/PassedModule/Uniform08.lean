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
theorem positive_seed_uniform_samples_Uniform08 (C : SeedAtlas a n)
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
        ∀ m, a.family.occurs m →
          ∃ e : Option (Fin n),
            let child := (s.actualLabels h (some e)).family
            ∃ b, child.valid b ∧
            ∃ emb : Fin m ↪ child.points b,
              m ≤ cost e ∧
              cost e ≤ max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none) ∧
              ∃ (x : Fin dParam → Ω) (v : child.points b → Fin r → Ω),
                (∀ y z, (∀ t, v y t = v z t) → y = z) ∧
                (∀ y, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v y) x)) ∧
                ∀ (pool : Finset (Fin m)) (l : ℕ),
                  ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points b),
                  ∃ encoded : (Fin l → ↥pool) ↪ (Fin l → Fin r → Ω),
                    (∀ y t, samples y t = emb (y t).val) ∧
                    (∀ y t, encoded y t = v (samples y t)) ∧
                    (∀ y t, Atlas.Query.holds c (chart (tag e))
                      (Sum.elim (encoded y t) x)) ∧
                    Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
                    cost e ^ l ≤
                      (max (Finset.univ.sup fun i : Fin n => cost (some i))
                        (cost none)) ^ l) := by
  obtain ⟨A,ring,dom,alg,jj,imm,receipt,base,op,ne,avoidU,i,test,seen,h,sub,run⟩ :=
    positive_seed_actual_child_W08 C f j p t compat g empty solvers
      citations hd dimension general ext
  refine ⟨A,ring,dom,alg,jj,imm,receipt,base,op,ne,avoidU,
    i,test,seen,h,sub,?_⟩
  intro coordinates forest cost m hm
  have checked := Stage.z04_checked_labels
    (seedStage a n C.D C.chart C.x i)
    h c one ho solve hs chart tag coordinates forest
  obtain ⟨e,_,⟨b,hb,⟨emb⟩⟩,le,top⟩ := run cost checked m hm
  obtain ⟨x,v,sep,hit⟩ := coordinates e b hb
  refine ⟨e,b,hb,emb,le,top,x,v,sep,hit,?_⟩
  intro pool l
  let samples : (Fin l → ↥pool) ↪
      (Fin l → ((seedStage a n C.D C.chart C.x i).actualLabels h
        (some e)).family.points b) :=
    ⟨fun y t => emb (y t).val, by
      intro y z eq
      funext t
      exact Subtype.ext (emb.injective (congrFun eq t))⟩
  refine ⟨samples,⟨fun y t => v (samples y t),?_⟩,
    fun _ _ => rfl,fun _ _ => rfl,
    fun y t => hit (samples y t),?_,Nat.pow_le_pow_left top l⟩
  · intro y z eq
    apply samples.injective
    funext t
    exact sep _ _ (fun u => congrFun (congrFun eq t) u)
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have small : pool.card ≤ m := by simpa using Finset.card_le_univ pool
    exact Nat.pow_le_pow_left (small.trans le) l

#print axioms positive_seed_uniform_samples_Uniform08
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
