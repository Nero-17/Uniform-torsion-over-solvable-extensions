import Family91
import AtlasStrat22Rank
import SamplesReachablePlans65
import SearchChart
import SearchDerived

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry Atlas Atlas.Query

theorem familyRankForest96 {α β R k Ω : Type} [DecidableEq α] [Encodable α]
    [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (label : β → α) (obj : β → Ranked K)
    (exactRank : ∀ x, (obj x).rank = Strat22.size (obj x).family)
    (step : ∀ x, ∃ j ps, parseCode (chartCheck one solve chart) j = some (label x, ps) ∧
      ∀ child ∈ ps.flatMap support, ∃ y, label y = child ∧
        ∃ b : Smaller Ranked.rank (obj x), b.val.family = (obj y).family ∧ AtlasLocal b.val)
    (node : Option (Fin n) → β)
    (coords : ∀ i, ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some i)).family.B,
      (s.actualLabels h (some i)).family.valid b →
      ∃ x : Fin p → Ω, ∃ v : (s.actualLabels h (some i)).family.points b ↪ (Fin r → Ω),
        ∀ y, Atlas.Query.holds c (chart (label (node i))) (Sum.elim (v y) x)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart)))
        (label (node i), d),
      let cost := fun i => (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (label (node i)) (trees i)).val
      (∀ i m, (s.actualLabels h (some i)).family.occurs m → m ≤ cost i) ∧
      (∀ m, a.family.occurs m →
        m ≤ max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i)))) := by
  let rank := fun x => Strat22.size (obj x).family
  let lex : ℕ × ℕ → ℕ × ℕ → Prop := Prod.Lex (· < ·) (· < ·)
  have wf : WellFounded lex := (inferInstance : WellFoundedRelation (ℕ × ℕ)).wf
  refine familyChartForest91 c one ho solve hs chart s h avoid label
    (InvImage lex rank) (InvImage.wf rank wf) ?_ node coords
  intro x
  obtain ⟨j, ps, ok, child⟩ := step x
  refine ⟨j, ps, ok, ?_⟩
  intro z hz
  obtain ⟨y, eq, b, e, loc⟩ := child z hz
  exact ⟨y, (Strat22.smaller (exactRank x) b e loc).2, eq⟩

#print axioms familyRankForest96
end Q473Plus.Effect.FiniteProof
