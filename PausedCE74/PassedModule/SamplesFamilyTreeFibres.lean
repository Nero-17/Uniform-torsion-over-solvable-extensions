import SamplesFamilyTreeBound
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped Classical
open FiniteProof CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_chart_family_tree_fibres (C : SeedAtlas a n)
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
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d)),
      let M := Finset.univ.sup (fun i => (FiniteProof.bound
        (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)
      (∀ m, a.family.occurs m → m ≤ M) ∧
      ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B, a.family.valid b →
        Finite (a.family.points b) ∧ Nat.card (a.family.points b) ≤ M) := by
  obtain ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,branch⟩ :=
    positive_seed_chart_family_tree_bound C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro R k Ω α fieldK fieldΩ algΩ p₀ r dec enc c one ho solve hs chart tag root trees
  obtain ⟨bound, count, _⟩ := branch c one ho solve hs chart tag root trees
  refine ⟨bound, ?_⟩
  intro b hb
  have fin : Finite (a.family.points b) := by
    by_contra hInf
    letI : Infinite (a.family.points b) := ⟨hInf⟩
    let M := Finset.univ.sup (fun i => (FiniteProof.bound
      (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)
    have tooMany : a.family.occurs (M + 1) :=
      ⟨b, hb, ⟨(⟨Fin.val, Fin.val_injective⟩ : Fin (M + 1) ↪ ℕ).trans (Infinite.natEmbedding _)⟩⟩
    exact (Nat.not_succ_le_self M) (bound (M + 1) tooMany)
  letI := Fintype.ofFinite (a.family.points b)
  refine ⟨fin, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact count hb (Function.Embedding.refl _)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
