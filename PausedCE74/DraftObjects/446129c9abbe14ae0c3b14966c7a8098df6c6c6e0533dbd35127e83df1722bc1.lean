import SamplesChartBaseDescent
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.projection90 (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (coordinates : ∀ i : Option (Fin n), ∀ b,
      (s.actualLabels h (some i)).family.valid b →
      ∃ (x : Fin p → Ω) (v : (s.actualLabels h (some i)).family.points b → Fin r → Ω),
        Function.Injective v ∧ ∀ y, holds c (chart (tag i)) (Sum.elim (v y) x))
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (large : (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag (some i)) (trees (some i))).val)) < m) :
    (a.family.powers.basePart s.V).valid b ∧
    (s.actualLabels h (some none)).family.occurs m ∧
    m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
      (tag none) (trees none)).val ∧
    ∀ i ≤ n, ∀ u : Fin i → Fin m,
      ¬ a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse := by
  have root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m := by
    rintro i l ⟨base, valid, ⟨q⟩⟩
    obtain ⟨x, v, sep, sat⟩ := coordinates i base valid
    let lift : Fin l ↪ {z : Fin r → Ω // holds c (chart (tag i)) (Sum.elim z x)} :=
      ⟨fun j => ⟨v (q j), sat (q j)⟩, fun _ _ e => q.injective (sep (congrArg Subtype.val e))⟩
    exact ⟨x, fun j => (lift j).val, fun _ _ e => lift.injective (Subtype.ext e),
      fun j => (lift j).property⟩
  exact s.samples_chart_base_descent h avoid c one ho solve hs chart tag root trees points hb large

#print axioms Stage.projection90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
