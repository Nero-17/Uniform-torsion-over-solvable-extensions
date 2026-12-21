import B10Field
import SamplesChartPrefix140
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
open scoped Classical
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.b10_field_prefix_native20 (s : Stage a n) (h : s.Valid)
    (U : Set ↥(a.family.powers.W n)) (sub : s.V n ⊆ U) (excluded : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ U)
    {k Ω α : Type} [Field k] [NumberField k] [Encodable k] [DecidableEq k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]

    (chart : α → Query k (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs (id : k → k) chart Ω (tag i) m)
    :
    ∃ solve : Query k Empty → Bool, (∀ q, solve q = true ↔ Atlas.Query.holds (id : k → k) q (Empty.elim : Empty → Ω)) ∧
    ∀ (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck (1 : k) solve chart))) (tag i,d)),
    ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (i : Fin n) (u : Fin i.val → Fin m)
    (good : a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse),
    let cost := fun j => (FiniteProof.bound
      (readPlans (parseCode (chartCheck (1 : k) solve chart))) (tag j) (trees j)).val
    m ≤ Finset.univ.sup cost ∧
    ((Finset.range m).filter (fun x => ¬ a.family.powers.good s.V points
      ((List.ofFn (fun j => (u j).val) ++ [x]).reverse))).card ≤ cost (Option.some i) := by
  obtain ⟨solve, hs, _⟩ := s.b10_field_seed h U sub excluded chart tag root
  refine ⟨solve, hs, ?_⟩
  intro trees b m points hb i u good
  exact s.samples_chart_prefix140 h (fun z hz hm => excluded z hz (sub hm))
    (id : k → k) 1 rfl solve hs chart tag root trees points hb i u good

#print axioms Stage.b10_field_prefix_native20
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
