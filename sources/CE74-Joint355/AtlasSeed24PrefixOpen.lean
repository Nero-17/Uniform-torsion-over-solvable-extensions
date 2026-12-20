import AtlasSeed23Prefix
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K Ω β ι : Type} [Field K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (k : ℕ) (width : ℕ → ℕ) (slots : ∀ j, PrefixSlots β ι j ≃ Fin (width j))
    (chart : ∀ j, Query K (Fin (width j)))
    (edge : ∀ j, Query K (Fin (width (j+1)) ⊕ Fin (width j)))
    (top : Query K (Fin (width n)))

theorem seed24PrefixOpen_spec
    (point : ∀ j, (Fin (width j) → Ω) → ↥(a.family.powers.W j) → Prop)
    (initial : ∀ x z, holds id (chart n) x → point n x z →
      (holds id top x ↔ z ∈ (seedStage a n C.D C.chart C.x k).V n))
    (sound : ∀ j x z, holds id (chart j) x → point j x z →
      ∀ y, holds id (edge j) (Sum.elim y x) → holds id (chart (j+1)) y →
        ∃ w, point (j+1) y w ∧ a.family.powers.p j w = z)
    (lift : ∀ j < n, ∀ x z, holds id (chart j) x → point j x z →
      (∃ w, w ∈ (seedStage a n C.D C.chart C.x k).V (j+1) ∧ a.family.powers.p j w = z) →
        ∃ y t, holds id (edge j) (Sum.elim y x) ∧ holds id (chart (j+1)) y ∧
          point (j+1) y t ∧ a.family.powers.p j t = z ∧
          t ∈ (seedStage a n C.D C.chart C.x k).V (j+1))
    (j : ℕ) (hj : j ≤ n) (x : PrefixSlots β ι j → Ω) (z : ↥(a.family.powers.W j))
    (hx : holds id (chart j) (x ∘ (slots j).symm))
    (hz : point j (x ∘ (slots j).symm) z) :
    holds id (seed23Prefix width slots chart edge top j) x ↔
      z ∈ (seedStage a n C.D C.chart C.x k).V j := by
  let start := seed23Start width top
  let s := seedStage a n C.D C.chart C.x k
  have aux : ∀ i ≤ n, ∀ u t, holds id (chart i) u → point i u t →
      (holds id (projectedQuery width chart edge start n (0,()) i) u ↔ t ∈ s.V i) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro u t hu ht
      simpa only [projectedQuery,projectedCodes_zero,imageQuery,start,seed23Start,
        Function.update_self] using initial u t hu ht
    | of_succ i hi ih =>
      intro u t hu ht
      have pq : projectedQuery width chart edge start n (0,()) i =
          stepImage (chart (i+1)) (edge i) (projectedQuery width chart edge start n (0,()) (i+1)) := by
        unfold projectedQuery
        rw [projectedCodes_step nextCode n (0,()) i hi]
        rfl
      have eq : s.V i = a.family.powers.p i '' s.V (i+1) := by
        simp only [s,seedStage,projectedSet,projectedCodes_step nextCode n (0,()) i hi]
        rfl
      rw [pq,stepImage_spec,eq]
      constructor
      · rintro ⟨y,hg,hy,hm⟩
        obtain ⟨w,hw,he⟩ := sound i u t hu ht y hg hy
        exact ⟨w,(ih y w hy hw).mp hm,he⟩
      · intro hit
        obtain ⟨y,w,hg,hy,hw,_,hm⟩ := lift i hi u t hu ht hit
        exact ⟨y,hg,hy,(ih y w hy hw).mpr hm⟩
  rw [seed23Prefix,holds_rename]
  exact aux j hj _ z hx hz

#print axioms seed24PrefixOpen_spec
end Q473Plus.Effect.FiniteProof.Project19
