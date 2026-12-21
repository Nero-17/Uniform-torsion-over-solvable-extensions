import U04ActualChild
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

theorem Stage.w09_actual_child_samples {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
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
        Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
        cost e ^ l ≤ (max (Finset.univ.sup fun i : Fin n => cost (some i)) (cost none)) ^ l := by
  classical
  obtain ⟨e, _, ⟨base, valid, ⟨emb⟩⟩, le, top⟩ :=
    s.u04_actual_child_max h points hb sub avoidU cost checked
  refine ⟨e, base, valid, emb, ⟨fun x i => emb (x i).val, ?_⟩, ?_, ?_, Nat.pow_le_pow_left top l⟩
  · intro x y eq
    funext i
    exact Subtype.ext (emb.injective (congrFun eq i))
  · intro x i
    rfl
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have small : pool.card ≤ m := by simpa using Finset.card_le_univ pool
    exact Nat.pow_le_pow_left (small.trans le) l

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
