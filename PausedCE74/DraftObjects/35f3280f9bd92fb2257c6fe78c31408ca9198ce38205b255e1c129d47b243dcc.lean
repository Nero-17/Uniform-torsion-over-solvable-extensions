import SearchProjection

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_full_bad_fibre {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (m : ℕ) (hm : (family a).occurs m) :
    ∃ (s : Finset ℕ) (op : List ℕ → Prop), m = s.card ∧
      (¬ op [] → (family b).occurs m) ∧
      (∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) → op xs →
        (∀ x ∈ s, ¬ op (x :: xs)) →
        ((family a).powers.fibrePart V xs.length).occurs m) ∧
      (∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) → ¬ op xs) := by
  classical
  obtain ⟨s, op, size, exceptional, step, top⟩ :=
    projection_sample family a b fs V base fibres avoid m hm
  subst m
  refine ⟨s, op, rfl, exceptional, ?_, top⟩
  intro xs hi mem good bad
  have h := step xs hi mem good
  have full : s.filter (fun x => ¬ op (x :: xs)) = s :=
    Finset.filter_true_of_mem bad
  rw [full, fibres _ hi] at h
  exact h

end Q473Plus.Effect.FiniteProof
