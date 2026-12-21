import W09
import U04ActualChild
import SamplesTreeCheckedRoot
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query

theorem Stage.y04_child_coordinate_samples {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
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
    (forest : ∀ e, SeedChartTree one solve chart (tag e)) (pool : Finset (Fin m)) (l : ℕ) :
    let cost := fun e => (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
      (tag e) (forest e).derives).val
    ∃ e : Option (Fin n),
      let child := (s.actualLabels h (some e)).family
      ∃ base, child.valid base ∧
      ∃ emb : Fin m ↪ child.points base,
      ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points base),
        (∀ x i, samples x i = emb (x i).val) ∧
        (∃ (x : Fin p → Ω) (v : (Fin l → ↥pool) ↪ (Fin l → Fin r → Ω)),
          ∀ y i, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v y i) x)) ∧
        Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
        cost e ^ l ≤ (max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none)) ^ l := by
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
  obtain ⟨e, base, valid, emb, samples, eq, le, top⟩ :=
    s.w09_actual_child_samples h points hb sub avoidU cost checked pool l
  obtain ⟨x, v, sep, hit⟩ := coordinates e base valid
  refine ⟨e, base, valid, emb, samples, eq, ⟨x, ⟨fun y i => v (samples y i), ?_⟩,
    fun y i => hit (samples y i)⟩, le, top⟩
  intro y z heq
  apply samples.injective
  funext i
  exact sep _ _ (fun t => congrFun (congrFun heq i) t)

#print axioms Stage.y04_child_coordinate_samples
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
