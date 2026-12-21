import SamplesSeedCountedPoints112
import SamplesSeedCountedCore116
import SamplesSeedAllPoints110
import CommonCertifiedFamily
import CommonDominantFamily
import CommonProjectiveHit
import SamplesSeedOrderedGeometry108
import SamplesAllTuples109
import CommonHitCount
import SamplesSeedOrderedThreshold105
import AtlasSourceEmptyCount
import SamplesSeedRankExact
import SamplesFibreThreshold67
import SamplesSeedRankParent
import Q473SamplesSeedSameBase
import Q473SamplesSeedPrefixes
import SamplesEmptyPrefixActualBase
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_diagonal119 (C : SeedAtlas a n)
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
    (ext : NormalizedExtension) (ha : AtlasLocal a)
    [NumberField K] [Algebra K ℂ] (ref : SimmonsTowsner (AlgebraicClosure K))
    (charts : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → ∀ b, d.family.valid b → CertifiedPowerInput d ∨ DominantModelData d ∨ ProjectivePowerData d) :
    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) ∧
        (∀ z : Option (Fin n), Prod.Lex (· < ·) (· < ·)
          (s.actualLabels h (some z)).rank a.rank ∧ AtlasLocal (s.actualLabels h (some z))) ∧
        ∃ (B : ℕ) (cost : Fin n → ℕ),
          (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) ∧
          (∀ e k, (s.actualLabels h (some (some e))).family.occurs k → k ≤ cost e) ∧
          (∀ m, a.family.occurs m → m ≤ max B (Finset.univ.sup cost)) ∧
          ∀ b, a.family.valid b →
          ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
            (∀ l, Nat.card (Fin l → a.family.points b) = m ^ l ∧
              Nat.card (Fin l → a.family.points b) ≤ (max B (Finset.univ.sup cost)) ^ l) ∧
            (∀ l : ℕ, 0 < l →
              Nat.card {v : Fin l → a.family.points b // ∀ i j, v i = v j} = m) ∧
            (Finset.univ.sup cost < m →
              (a.family.powers.basePart s.V).valid b ∧ m ≤ B ∧
              ∀ j ≤ n, ∀ l, ∀ u : Fin l → a.family.points b, ∀ ρ : Fin j → Fin l,
                (∀ i k, ρ i = ρ k → e.symm (u (ρ i)) = e.symm (u (ρ k))) ∧
                ¬ a.family.powers.good s.V e.toEmbedding
                  (List.ofFn (fun i => (e.symm (u (ρ i))).val)).reverse)) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,ranks,B,cost,bottom,fibres,total,all⟩ :=
    positive_seed_counted_points112 C f j p t compat g empty solvers citations hd dimension general
      ext ha ref charts
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,ranks,B,cost,bottom,fibres,total,?_⟩
  intro b hb
  let s := seedStage a n C.D C.chart C.x i
  let costs : Option (Fin n) → ℕ := fun z => Option.rec B cost z
  have cap : ∀ z k, (s.actualLabels h (some z)).family.occurs k → k ≤ costs z := by
    intro z
    cases z with
    | none => exact bottom
    | some j => exact fibres j
  obtain ⟨m,e,_,large⟩ := Q473Plus.Effect.FiniteProof.allTuples109 s h avoid costs cap hb
  have card : Nat.card (a.family.points b) = m := by
    rw [Nat.card_congr e.symm, Nat.card_fin]
  refine ⟨m,e,?_,?_,?_⟩
  · intro l
    rw [← card]
    exact (all b hb).2.2.2 l
  · intro l hl
    let diag : {v : Fin l → a.family.points b // ∀ i j, v i = v j} ≃ a.family.points b :=
      { toFun := fun v => v.val ⟨0,hl⟩
        invFun := fun x => ⟨fun _ => x, fun _ _ => rfl⟩
        left_inv := by
          intro v
          exact Subtype.ext (funext (fun k => v.property ⟨0,hl⟩ k))
        right_inv := fun _ => rfl }
    exact (Nat.card_congr diag).trans card
  intro gt
  obtain ⟨valid,small,bad⟩ := large gt
  refine ⟨valid,small,?_⟩
  intro j hj l u ρ
  exact ⟨fun i k eq => congrArg (fun z => e.symm (u z)) eq,
    (bad j hj (fun z => u (ρ z))).2⟩

#print axioms positive_seed_diagonal119
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
