import SamplesPolarEmpty220

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine

theorem polarExtend221 {K : Type} [Field K] {d : Ranked K} {N m : ℕ}
    (s : Stage d N) (h : s.Valid) (cost : Option (Fin N) → ℕ)
    {b : Spec (CommRingCat.of K) ⟶ d.family.B} (e : Fin m ≃ d.family.points b)
    (child : ∀ j : Fin N, ∀ v : Fin j.val → d.family.points b,
      let xs := List.ofFn (fun a => (e.symm (v a)).val)
      d.family.powers.good s.V e.toEmbedding xs.reverse →
      (∀ x : Fin m, ¬ d.family.powers.good s.V e.toEmbedding (x.val :: xs.reverse)) →
      (s.actualLabels h (some (some j))).family.occurs m ∧ m ≤ cost (some j))
    (j : Fin N) (large : cost (some j) < m) (v : Fin j.val → d.family.points b)
    (good : d.family.powers.good s.V e.toEmbedding
      (List.ofFn (fun a => (e.symm (v a)).val)).reverse) :
    ∃ x : d.family.points b, d.family.powers.good s.V e.toEmbedding
      ((e.symm x).val :: (List.ofFn (fun a => (e.symm (v a)).val)).reverse) := by
  by_contra missing
  apply (not_le_of_gt large)
  refine (child j v good ?_).2
  intro x hx
  exact missing ⟨e x,by simpa using hx⟩

#print axioms polarExtend221
end Q473Plus.Effect.Payload
