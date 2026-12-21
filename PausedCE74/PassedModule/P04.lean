import N04
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped Classical
open FiniteProof CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem p04_indexed_child_samples (C : SeedAtlas a n)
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
    (coordinates : ∀ e : Option (Fin n),
      let family := (s.actualLabels h (Option.some e)).family
      ∀ base : Spec (CommRingCat.of K) ⟶ family.B, family.valid base →
        ∃ (x : Fin p → Ω) (v : family.points base → Fin r → Ω),
          (∀ y z, (∀ i, v y i = v z i) → y = z) ∧
          ∀ y, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v y) x))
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
      (∀ e : Option (Fin n),
        let child := (s.actualLabels h (some e)).family
        ∀ base : Spec (CommRingCat.of K) ⟶ child.B, child.valid base →
          ∀ (J : Type) [Fintype J], (J ↪ child.points base) →
            ∀ l : ℕ, Fintype.card (Fin l → J) ≤
              (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
                (tag e) (trees e)).val ^ l) ∧
      ∀ pool : Finset (Fin m), ∀ l : ℕ,
        Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)) ^ l) := by
  obtain ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,desc⟩ :=
    n04_positive_classified_children C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro R k Ω α fieldK fieldΩ algΩ p₀ r dec enc c one ho solve hs chart tag coordinates node label height roots classify b m points hb
  obtain ⟨trees, childBound, poolBound⟩ :=
    desc c one ho solve hs chart tag coordinates node label height roots classify points hb
  refine ⟨trees, ?_, poolBound⟩
  intro e child base valid J inst samples l
  have bound := childBound e (Fintype.card J)
    ⟨base, valid, ⟨(Fintype.equivFin J).symm.toEmbedding.trans samples⟩⟩
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left bound l

#print axioms p04_indexed_child_samples
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

