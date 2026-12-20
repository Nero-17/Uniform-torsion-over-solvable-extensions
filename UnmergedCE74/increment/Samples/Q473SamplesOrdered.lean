import SearchProjection

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem projection_sample_append {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (m : ℕ) (hm : (family a).occurs m) :
    ∃ (s : Finset ℕ) (op : List ℕ → Prop), m = s.card ∧
      (¬ op [] → (family b).occurs s.card) ∧
      (∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) → op xs →
        (family (fs[xs.length]?.getD b)).occurs
          (s.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) → ¬ op xs) := by
  obtain ⟨s, op, size, exceptional, step, top⟩ :=
    projection_sample family a b fs V base fibres avoid m hm
  refine ⟨s, fun xs => op xs.reverse, size, ?_, ?_, ?_⟩
  · simpa using exceptional
  · intro xs hi mem good
    have h := step xs.reverse (by simpa using hi)
      (fun x hx => mem x (by simpa using hx)) good
    simpa [List.reverse_append] using h
  · intro xs he mem
    exact top xs.reverse (by simpa using he) (fun x hx => mem x (by simpa using hx))

end Q473Plus.Effect.FiniteProof
