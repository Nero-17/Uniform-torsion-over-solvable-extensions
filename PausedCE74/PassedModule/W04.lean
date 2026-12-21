import U04ActualChild
import SamplesTreeCheckedRoot
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query

theorem Stage.w04_actual_chart_embedding {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoidU : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)
    {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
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
    (forest : ∀ e, SeedChartTree one solve chart (tag e)) :
    let cost := fun e => (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
      (tag e) (forest e).derives).val
    ∃ e : Option (Fin n), (s.actualLabels h (some e)).family.occurs m ∧
      ∃ (x : Fin p → Ω) (v : Fin m ↪ (Fin r → Ω)),
        (∀ j, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v j) x)) ∧
        m ≤ cost e ∧ m ≤ max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none) := by
  intro cost
  have realize : ∀ e d, (s.actualLabels h (some e)).family.occurs d →
      ∃ (x : Fin p → Ω) (v : Fin d ↪ (Fin r → Ω)),
        ∀ j, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v j) x) := by
    rintro e d ⟨base, valid, ⟨samples⟩⟩
    obtain ⟨x, v, sep, hit⟩ := coordinates e base valid
    refine ⟨x, ⟨fun j => v (samples j), ?_⟩, fun j => hit (samples j)⟩
    intro i j eq
    exact samples.injective (sep _ _ (fun t => congrFun eq t))
  have checked : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ cost e := by
    intro e d occ
    obtain ⟨x,v,hit⟩ := realize e d occ
    exact (forest e).checkedRoot c ho hs d ⟨x, v, v.injective, hit⟩
  obtain ⟨e, occ, emb, _, upper⟩ := s.u04_actual_child_max h points hb sub avoidU cost checked
  obtain ⟨x,v,hit⟩ := realize e m emb
  have small := (forest e).checkedRoot c ho hs m ⟨x, v, v.injective, hit⟩
  exact ⟨e, occ, x, v, hit, small, small.trans upper⟩

#print axioms Stage.w04_actual_chart_embedding
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
