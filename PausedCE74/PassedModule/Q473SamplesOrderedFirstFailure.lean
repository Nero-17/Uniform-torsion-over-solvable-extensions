import Q473SamplesFirstStopFullPool
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_seed_ordered_stop_branch_sum (C : SeedAtlas a n)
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
              m + (∑ j ∈ (Finset.univ : Finset (Fin ys.length)).filter (fun j => xs.length ≤ j.val),
                ((Finset.range m).filter (fun x =>
                  ¬ a.family.powers.good s.V points (ys.take j.val ++ [x]).reverse)).card) ≤
                (FiniteProof.bound (readPlans (parseCode verify))
                  (tag (some ⟨ys.length, hi⟩)) (trees (some ⟨ys.length, hi⟩))).val +
                ∑ j ∈ (Finset.univ : Finset (Fin ys.length)).filter (fun j => xs.length ≤ j.val),
                  let e : Option (Fin n) := some ⟨(ys.take j.val).length, by
                    rw [List.length_take]
                    exact lt_of_le_of_lt (min_le_right _ _) hi⟩
                  (FiniteProof.bound (readPlans (parseCode verify)) (tag e) (trees e)).val) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,counts⟩ :=
    positive_seed_ordered_first_stop_full_pool C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro b m points hb len coords hlen xs path
  obtain ⟨ys,hi,pre,allGood,stop,repeatBad,full,plans⟩ := counts points hb coords hlen path
  refine ⟨ys,hi,pre,allGood,stop,repeatBad,full,?_⟩
  intro α dec enc verify occ safe tag root trees
  obtain ⟨last,levels⟩ := plans verify occ safe tag root trees
  refine Nat.add_le_add last (Finset.sum_le_sum ?_)
  intro j _
  exact levels j.val j.isLt.le (by
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_right _ _) hi)


theorem ordered_first_failure (P : ℕ → Prop) (r : ℕ) (zero : P 0) (bad : ¬ P r) :
    ∃ j < r, (∀ i ≤ j, P i) ∧ ¬ P (j + 1) := by
  classical
  have ex : ∃ i, ¬ P i := ⟨r,bad⟩
  have bound : Nat.find ex ≤ r := Nat.find_min' ex bad
  have fail : ¬ P (Nat.find ex) := Nat.find_spec ex
  have pos : Nat.find ex ≠ 0 := by
    intro he
    rw [he] at fail
    exact fail zero
  refine ⟨Nat.find ex - 1, by omega, ?_, ?_⟩
  · intro i hi
    exact Classical.byContradiction (Nat.find_min ex (show i < Nat.find ex by omega))
  · rw [Nat.sub_add_cancel (show 1 ≤ Nat.find ex by omega)]
    exact fail

theorem orderedStop_empty_levels (xs ys : List ℕ) (same : xs.length = ys.length) :
    (Finset.univ : Finset (Fin ys.length)).filter (fun j => xs.length ≤ j.val) = ∅ := by
  ext j
  have h : ¬ xs.length ≤ j.val := by
    rw [same]
    exact Nat.not_le_of_lt j.isLt
  simp [h]

theorem ordered_pool_first_failure {m r : ℕ} (coords : Fin r → Fin m)
    (good : List ℕ → Prop) (zero : good [])
    (bad : ¬ good (List.ofFn (fun i => (coords i).val)).reverse) :
    let xs := List.ofFn (fun i => (coords i).val)
    ∃ j < r, (∀ i ≤ j, good (xs.take i).reverse) ∧ ¬ good (xs.take (j + 1)).reverse := by
  apply ordered_first_failure (fun i => good ((List.ofFn (fun k => (coords k).val)).take i).reverse) r
  · simpa using zero
  · have h : (List.ofFn (fun i => (coords i).val)).length = r := List.length_ofFn
    simpa only [List.take_of_length_le (le_of_eq h)] using bad

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
