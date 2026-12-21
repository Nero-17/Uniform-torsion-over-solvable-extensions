import W04
import W08
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_chart_samples_Y09 (C : SeedAtlas a n)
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
    (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      (∀ N : ℕ, i < N → i ∈ (Finset.range N).filter
        (fun k => seedValid C.x C.E C.rel k = true)) ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
      ∀ {m : ℕ}, a.family.occurs m → ∀ {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (coordinates : ∀ e : Option (Fin n),
      let child := (s.actualLabels h (some e)).family
      ∀ base : Spec (CommRingCat.of K) ⟶ child.B, child.valid base →
        ∃ (x : Fin p → Ω) (v : child.points base → Fin r → Ω),
          (∀ y z, (∀ i, v y i = v z i) → y = z) ∧
          ∀ y, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v y) x))
    (forest : ∀ e, SeedChartTree one solve chart (tag e)),
    let cost := fun e => (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
      (tag e) (forest e).derives).val
    ∃ e : Option (Fin n), (s.actualLabels h (some e)).family.occurs m ∧
      ∃ (x : Fin p → Ω) (v : Fin m ↪ (Fin r → Ω)),
        (∀ j, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v j) x)) ∧
        ∀ (pool : Finset (Fin m)) (l : ℕ),
          ∃ samples : (Fin l → ↥pool) ↪ (Fin l → Fin r → Ω),
            (∀ y i, samples y i = v (y i).val) ∧
            (∀ y i, Atlas.Query.holds c (chart (tag e)) (Sum.elim (samples y i) x)) ∧
            Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
            Fintype.card (Fin l → ↥pool) ≤
              (max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none)) ^ l) := by
  obtain ⟨R₀,ring,dom,alg,k₀,imm,r₀,base,op,ne,avoidU,i,test,range,h,sub,_⟩ :=
    positive_seed_actual_child_W08 C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R₀,ring,dom,alg,k₀,imm,r₀,base,op,ne,avoidU,i,test,range,h,sub,?_⟩
  intro m hm R k Ω α fk fΩ ak p₀ r dec enc c one ho solve hs chart tag coordinates forest cost
  obtain ⟨b,hb,⟨points⟩⟩ := hm
  obtain ⟨e,occ,x,v,hit,small,upper⟩ :=
    Stage.w04_actual_chart_embedding (seedStage a n C.D C.chart C.x i) h
      points hb sub avoidU c one ho solve hs chart tag coordinates forest
  refine ⟨e,occ,x,v,hit,?_⟩
  intro pool l
  have le : pool.card ≤ m := by simpa using Finset.card_le_univ pool
  let samples : (Fin l → ↥pool) ↪ (Fin l → Fin r → Ω) :=
    { toFun := fun y t => v (y t).val
      inj' := by
        intro y z eq
        funext t
        exact Subtype.ext (v.injective (congrFun eq t)) }
  refine ⟨samples, fun _ _ => rfl, fun y t => hit (y t).val, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact ⟨Nat.pow_le_pow_left (le.trans small) l, Nat.pow_le_pow_left (le.trans upper) l⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
