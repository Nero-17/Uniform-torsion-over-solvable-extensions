import Q473SamplesNoLarge

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry
open scoped Classical
theorem projection_derived_pool {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (cost : α → ℕ)
    (baseBound : ∀ m, (family b).occurs m → m ≤ cost b)
    (child : ∀ i < fs.length, ∀ k, (family (fs[i]?.getD b)).occurs k →
      k ≤ cost (fs[i]?.getD b))
    (m : ℕ) (hm : (family a).occurs m) :
    ∃ (s : Finset ℕ) (op : List ℕ → Prop), m = s.card ∧
      s.card ≤ max (cost b) ((Finset.range fs.length).sup (fun i => cost (fs[i]?.getD b))) ∧
      (¬ op [] → (family b).occurs s.card) ∧
      (∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) → op xs →
        (family (fs[xs.length]?.getD b)).occurs (s.filter (fun x => ¬ op (x :: xs))).card) ∧
      (∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) → ¬ op xs) := by
  obtain ⟨s, op, size, exceptional, step, top⟩ :=
    projection_sample family a b fs V base fibres avoid m hm
  refine ⟨s, op, size, ?_, exceptional, step, top⟩
  apply Nat.le_of_not_gt
  intro large
  exact projection_no_large_test family a b fs V base fibres avoid cost baseBound child
    ⟨s, large, size ▸ hm⟩

#print axioms projection_derived_pool
end Q473Plus.Effect.FiniteProof

