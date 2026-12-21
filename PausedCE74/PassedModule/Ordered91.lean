import W09
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

theorem Stage.ordered_child_pref91 {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoidU : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)
    (cost : Option (Fin n) → ℕ)
    (checked : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ cost e) (pool : Finset (Fin m)) (l : ℕ) :
    ∃ e : Option (Fin n),
      let child := (s.actualLabels h (some e)).family
      ∃ base, child.valid base ∧
      ∃ emb : Fin m ↪ child.points base,
      ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points base),
        (∀ x i, samples x i = emb (x i).val) ∧
        (∀ x : Fin l → ↥pool, ∀ t ≤ l,
          ((List.ofFn (samples x)).take t).length = t ∧
          (List.ofFn (samples x)).take t =
            (List.ofFn (fun i => emb (x i).val)).take t ∧
          ((List.ofFn (samples x)).take t).reverse =
            ((List.ofFn (fun i => emb (x i).val)).take t).reverse) ∧
        Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
        cost e ^ l ≤ (max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none)) ^ l := by
  obtain ⟨e, base, valid, emb, samples, coord, small, large⟩ :=
    s.w09_actual_child_samples h points hb sub avoidU cost checked pool l
  refine ⟨e, base, valid, emb, samples, coord, ?_, small, large⟩
  intro x t ht
  have eq : samples x = fun i => emb (x i).val := funext (coord x)
  rw [eq]
  exact ⟨by simp [List.length_take, min_eq_left ht], rfl, rfl⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
