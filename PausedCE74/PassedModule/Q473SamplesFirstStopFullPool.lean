import Q473SamplesSeedBlockedPathCounts
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_seed_ordered_first_stop_full_pool (C : SeedAtlas a n)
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
        ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
          (points : Fin m ↪ a.family.points b), a.family.valid b →
          ∀ {r : ℕ} (coords : Fin r → Fin m), r ≤ n →
          let xs := List.ofFn (fun i => (coords i).val)
          (∀ j ≤ xs.length, a.family.powers.good s.V points (xs.take j).reverse) →
          ∃ (ys : List ℕ) (hi : ys.length < n), xs <+: ys ∧
            (∀ j ≤ ys.length, a.family.powers.good s.V points (ys.take j).reverse) ∧
            (∀ x < m, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
            (∀ i, ¬ a.family.powers.good s.V points (ys ++ [(coords i).val]).reverse) ∧
            ((Finset.range m).filter (fun x =>
              ¬ a.family.powers.good s.V points (ys ++ [x]).reverse)) = Finset.range m ∧
            ∀ {α : Type} [DecidableEq α] [Encodable α]
              (verify : α → Instruction α → ℕ → Bool) (occ : α → ℕ → Prop),
              (∀ x v t, verify x v t = true → ∀ k, occ x k → sampleCheck occ k v) →
              ∀ tag : Option (Fin n) → α,
              (∀ e k, (s.actualLabels h (some e)).family.occurs k → occ (tag e) k) →
              ∀ trees : ∀ e, ∃ d, Derives (readPlans (parseCode verify)) (tag e, d),
              (m ≤ (FiniteProof.bound (readPlans (parseCode verify))
                (tag (some ⟨ys.length, hi⟩)) (trees (some ⟨ys.length, hi⟩))).val) ∧
              ∀ j ≤ ys.length, ∀ hj : (ys.take j).length < n,
                ((Finset.range m).filter (fun x =>
                  ¬ a.family.powers.good s.V points (ys.take j ++ [x]).reverse)).card ≤
                    (FiniteProof.bound (readPlans (parseCode verify))
                      (tag (some ⟨(ys.take j).length, hj⟩))
                      (trees (some ⟨(ys.take j).length, hj⟩))).val) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,counts⟩ :=
    positive_seed_blocked_path_counts C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro b m points hb len coords hlen
  let xs := List.ofFn (fun i => (coords i).val)
  have bound : xs.length ≤ n := by simpa only [xs, List.length_ofFn] using hlen
  change (∀ j ≤ xs.length, a.family.powers.good (seedStage a n C.D C.chart C.x i).V points (xs.take j).reverse) → _
  intro path
  obtain ⟨ys,hi,pre,allGood,stop,trees⟩ := counts points hb xs bound path
  refine ⟨ys,hi,pre,allGood,stop,fun i => stop _ (coords i).isLt,?_,trees⟩
  ext x
  rw [Finset.mem_filter]
  exact ⟨And.left, fun hx => ⟨hx, stop x (Finset.mem_range.mp hx)⟩⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
