import Q473SamplesBounds

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem occurs_bound_iff_no_large_test {K : Type} [Field K]
    (F : Payload.GeometricFamily K) (B : ℕ) :
    (∀ m, F.occurs m → m ≤ B) ↔
      ¬ ∃ s : Finset ℕ, B < s.card ∧ F.occurs s.card := by
  constructor
  · rintro bound ⟨s, large, hs⟩
    exact (Nat.not_le_of_lt large) (bound _ hs)
  · intro h m hm
    by_contra! large
    exact h ⟨Finset.range m, by simpa only [Finset.card_range] using large,
      by simpa only [Finset.card_range] using hm⟩

theorem projection_no_large_test {K α : Type} [Field K]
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
      k ≤ cost (fs[i]?.getD b)) :
    ¬ ∃ s : Finset ℕ,
      max (cost b) ((Finset.range fs.length).sup (fun i => cost (fs[i]?.getD b))) < s.card ∧
      (family a).occurs s.card := by
  exact (occurs_bound_iff_no_large_test (family a) _).mp
    (projection_sample_child_bound family a b fs V base fibres avoid cost baseBound child)

#print axioms projection_no_large_test
end Q473Plus.Effect.FiniteProof
