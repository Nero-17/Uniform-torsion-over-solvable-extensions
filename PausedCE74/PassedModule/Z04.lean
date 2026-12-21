import W09
import U04ActualChild
import SamplesTreeCheckedRoot
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query

theorem Stage.z04_checked_labels {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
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
    ∀ e d, (s.actualLabels h (some e)).family.occurs d →
      d ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag e) (forest e).derives).val := by
  rintro e d ⟨base, valid, ⟨points⟩⟩
  obtain ⟨x, v, sep, hit⟩ := coordinates e base valid
  exact (forest e).checkedRoot c ho hs d
    ⟨x, fun j => v (points j),
      fun i j eq => points.injective (sep _ _ (fun t => congrFun eq t)),
      fun j => hit (points j)⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
