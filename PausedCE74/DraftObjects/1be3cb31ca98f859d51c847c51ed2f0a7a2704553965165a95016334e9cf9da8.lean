import SamplesEmitPoints
import Q473SamplesParsedPointsOrdered

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.emit_points_ordered {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (u : Option (Fin n) → Instruction α) (t : Option (Fin n) → ℕ)
    (yes : ∀ i, verify (tag i) (u i) (t i) = true)
    (below : ∀ i y, y ∈ (plans (u i)).flatMap support →
      ∃ d, Derives (readPlans (parseCode verify)) (y,d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b) :
    let trees := fun i => emit_code verify (tag i) (u i) (t i) (yes i) (below i)
    let B := fun i => (FiniteProof.bound (readPlans (parseCode verify)) (tag i) (trees i)).val
    (∀ xs : List ℕ, ∀ hi : xs.length < n, a.family.powers.good s.V points xs.reverse →
      ((Finset.range m).filter (fun x =>
        ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)).card ≤
          B (some ⟨xs.length, hi⟩)) ∧
    (Finset.univ.sup (fun i : Fin n => B (some i)) < m →
      (∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse) ∧
      (∀ i ≤ n, ∀ v : Fin i → Fin m,
        ¬ a.family.powers.good s.V points (List.ofFn (fun j => (v j).val)).reverse) ∧
      (s.actualLabels h (some none)).family.occurs m ∧ m ≤ B none) := by
  intro trees B
  constructor
  · intro xs hi good
    let i : Option (Fin n) := some ⟨xs.length, hi⟩
    exact s.emit_points_bad_bound h points hb xs hi good verify occ safe
      (tag i) (root i) (u i) (t i) (yes i) (below i)
  · exact s.samples_parsed_points_ordered h avoid verify occ safe tag root trees points hb

#print axioms Stage.emit_points_ordered
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
