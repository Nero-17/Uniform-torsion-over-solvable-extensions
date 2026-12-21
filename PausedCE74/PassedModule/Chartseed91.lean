import ChartSeed90
import SamplesChartBaseDescent

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
  {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω]
  [DecidableEq α] [Encodable α] {p r : ℕ}

theorem Stage.chartseed91 (s : Stage a n) (h : s.Valid)
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p)) (tag : Option (Fin n) → α)
    (coords : ∀ i, ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some i)).family.B,
      (s.actualLabels h (some i)).family.valid b →
      ∃ (x : Fin p → Ω) (v : (s.actualLabels h (some i)).family.points b → Fin r → Ω),
        Function.Injective v ∧ ∀ y, Atlas.Query.holds c (chart (tag i)) (Sum.elim (v y) x))
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d)) :
    ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m ∧
      m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag i) (trees i)).val ∧
      ∀ d : ℕ, Atlas.Query.holds c (fibreLeaf one (chart (tag i)) d)
        (Empty.elim : Empty → Ω) → m ≤ d := by
  rintro i m ⟨b,hb,⟨pts⟩⟩
  obtain ⟨x,v,inj,hit⟩ := coords i b hb
  have occ : chartOccurs c chart Ω (tag i) m :=
    ⟨x,v ∘ pts,inj.comp pts.injective,fun j => hit (pts j)⟩
  refine ⟨occ,?_,?_⟩
  · exact checkedPlans (parseCode (chartCheck one solve chart))
      (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
      (tag i) (trees i) m occ
  · intro d hd
    exact fibreLeaf_sound c one ho solve hs (chart (tag i)) d ((hs _).mpr hd)
      x (v ∘ pts) (inj.comp pts.injective) (fun j => hit (pts j))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
