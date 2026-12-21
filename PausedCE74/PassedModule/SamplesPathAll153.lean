import SearchPathEnd
import SamplesAllTuples109
import Q473SamplesStagePrefixPool
import SearchPath

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (leaf : BranchPath → ℕ → Bool) (gate : BranchPath → ℕ → ℕ → ℕ → Bool)
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (cut : ∀ x n i v, gate x n i v = true →
      let a := pathFamily root A x
      atlasTest A a n i = true ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (atlasStage A a n i).V n)
    (hit : ∀ x, (∃ d, leaf x d = true) ∨ ∃ n i v, gate x n i v = true)

open scoped Classical
include good small cut hit in
theorem pathAllSamples153 (x : BranchPath) (n i v : ℕ) (pass : gate x n i v = true)
    {b : Spec (CommRingCat.of K) ⟶ (pathFamily root A x).family.B}
    (hb : (pathFamily root A x).family.valid b) :
    let a := pathFamily root A x
    let s := atlasStage A a n i
    let cost := fun z => postBound (parseCode (pathVerify leaf gate)) (descendPath x n i z)
      (all_halt _ (pathFamily root A) (path_step root A leaf gate cut hit) _
        (path_good root A good (descendPath x n i z)))
    ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
      m ≤ max (cost none) (Finset.univ.sup (fun j : Fin n => cost (some j))) ∧
      (∀ j : Fin n, ∀ u : Fin j.val → a.family.points b,
        a.family.powers.good s.V e.toEmbedding (List.ofFn (fun t => (e.symm (u t)).val)).reverse →
        ((Finset.range m).filter (fun y => ¬ a.family.powers.good s.V e.toEmbedding
          ((List.ofFn (fun t => (e.symm (u t)).val) ++ [y]).reverse))).card ≤ cost (some j)) ∧
      (Finset.univ.sup (fun j : Fin n => cost (some j)) < m →
        ¬ a.family.powers.good s.V e.toEmbedding [] ∧
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun t => (e.symm (u t)).val)).reverse) := by
  intro a s cost
  obtain ⟨ok,avoid⟩ := cut x n i v pass
  have h : s.Valid := atlasStage_sound A _ _ _ ok
  have cap : ∀ z k, (s.actualLabels h (some z)).family.occurs k → k ≤ cost z := by
    intro z
    have child : Degree.familyBound (pathFamily root A (descendPath x n i z)).family (cost z) :=
      post_result _ (pathFamily root A) (path_safe root A leaf gate good small cut) _ _
    rw [path_labels root A x n i ok z] at child
    rintro k ⟨q,hq,⟨emb⟩⟩
    obtain ⟨fin,le⟩ := child q hq
    letI : Finite ((s.actualLabels h (Option.some z)).family.points q) := fin
    exact (by simpa using Nat.card_le_card_of_injective emb emb.injective :
      k ≤ Nat.card ((s.actualLabels h (some z)).family.points q)).trans le
  obtain ⟨m,e,smallM,down⟩ := allTuples109 s h avoid cost cap hb
  refine ⟨m,e,smallM,?_,?_⟩
  · intro j u live
    exact cap (some j) _ (s.orderedPrefixPool h e.toEmbedding hb j (fun t => e.symm (u t)) live)
  intro large
  obtain ⟨valid,base,all⟩ := down large
  refine ⟨?_,valid,base,fun j hj u => (all j hj u).2⟩
  simpa using (all 0 (Nat.zero_le n) (fun j => Fin.elim0 j)).2

#print axioms pathAllSamples153
end Q473Plus.Effect.FiniteProof

