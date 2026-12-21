import T04
import T08
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

theorem Stage.u04_actual_child_max {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoidU : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)
    (cost : Option (Fin n) → ℕ)
    (checked : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ cost e) :
    ∃ e : Option (Fin n), (s.actualLabels h (some e)).family.occurs m ∧
      (∃ base, (s.actualLabels h (some e)).family.valid base ∧
        Nonempty (Fin m ↪ (s.actualLabels h (some e)).family.points base)) ∧
      m ≤ cost e ∧ cost e ≤ max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none) := by
  classical
  have upper : ∀ i : Fin n, cost (some i) ≤ Finset.univ.sup (fun j : Fin n => cost (some j)) :=
    fun i => Finset.le_sup (f := fun j => cost (some j)) (Finset.mem_univ i)
  by_cases good : a.family.powers.good s.V points []
  · obtain ⟨ys, hi, _, _, _, occ, le, top, _⟩ :=
      s.prefixStopActualBound h points hb sub avoidU [] (Nat.zero_le n) good
        (fun i => cost (some i)) _ (cost none) upper (fun i => checked (some i))
    refine ⟨some ⟨ys.length, hi⟩, occ, ?_, le, top.trans (le_max_left _ _)⟩
    obtain ⟨base, valid, emb⟩ := occ
    exact ⟨base, valid, emb⟩
  · obtain ⟨_, occ, emb, le, _, _⟩ := s.t04_bad_empty_max h hb points good cost (checked none)
    exact ⟨none, occ, emb, le, le_max_right _ _⟩

#print axioms Stage.u04_actual_child_max
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
