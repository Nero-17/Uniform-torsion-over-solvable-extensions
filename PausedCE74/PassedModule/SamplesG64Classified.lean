import SamplesG64PositiveCoordinates
import SamplesG64Coordinates
import Q473SamplesSeedChartFamilyRoot
import Q473SamplesSeedChartBase
import Q473SamplesSeedChartStop
import Q473SamplesSeedPrefixes
import SamplesChartBaseDescent
import FiberStageAllPrefixes
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped Classical
open FiniteProof CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_chart_classified (C : SeedAtlas a n)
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
        ∀ {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (charts : ∀ e : Option (Fin n),
      let family := (s.actualLabels h (Option.some e)).family
      ∀ base : Spec (CommRingCat.of K) ⟶ family.B, family.valid base →
        ∃ (x : Fin p → Ω) (rel : family.points base → (Fin r → Ω) → Prop),
          (∀ y, ∃ w, rel y w) ∧
          (∀ y w, rel y w → Atlas.Query.holds c (chart (tag e)) (Sum.elim w x)) ∧
          ∀ y z w, rel y w → rel z w → y = z)
    (node : Type) (label : node → α) (height : node → ℕ)
    (roots : ∀ e, ∃ a, label a = tag e)
    (classify : ∀ a : node,
      (∃ d, Atlas.Query.holds c (fibreLeaf one (chart (label a)) d) (Empty.elim : Empty → Ω)) ∨
      ∃ l u : node, height l < height a ∧ height u < height a ∧
        ∀ (x : Fin p → Ω) (w : Fin r → Ω),
          Atlas.Query.holds c (chart (label a)) (Sum.elim w x) →
          Atlas.Query.holds c (chart (label l)) (Sum.elim w x) ∨
          Atlas.Query.holds c (chart (label u)) (Sum.elim w x))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b),
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      ∀ pool : Finset (Fin m), ∀ l : ℕ,
        Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)) ^ l) := by
  obtain ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,desc⟩ :=
    positive_seed_chart_coordinates C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro R k Ω α fieldK fieldΩ algΩ p₀ r dec enc c one ho solve hs chart tag charts node label height roots classify b m points hb
  have trees : ∀ d : ℕ, ∀ a : node, height a < d → SeedChartTree one solve chart (label a) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      exact False.elim (Nat.not_lt_zero _ ha)
    | succ d ih =>
      intro a ha
      rcases classify a with ⟨degree, leaf⟩ | ⟨l,u,hl,hu,cover⟩
      · exact .leaf (label a) degree ((hs _).mpr leaf)
      · exact .split (label a) (label l) (label u)
          ((hs _).mpr ((splitQuery_spec c one ho (chart (label a)) (chart (label l))
            (chart (label u))).mpr cover))
          (ih l (lt_of_lt_of_le hl (Nat.le_of_lt_succ ha)))
          (ih u (lt_of_lt_of_le hu (Nat.le_of_lt_succ ha)))
  have forest : ∀ e, SeedChartTree one solve chart (tag e) := by
    intro e
    obtain ⟨a,ha⟩ := roots e
    rw [← ha]
    exact trees _ a (Nat.lt_succ_self _)
  refine desc c one ho solve hs chart tag ?_ forest points hb
  intro e
  dsimp only
  intro base hb'
  obtain ⟨x, rel, total, sound, unique⟩ := charts e base hb'
  choose v hv using total
  refine ⟨x,v,?_,fun y => sound y _ (hv y)⟩
  intro y z eq
  have same : v y = v z := funext eq
  exact unique y z (v z) (by rw [← same]; exact hv y) (hv z)

#print axioms positive_seed_chart_classified
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
