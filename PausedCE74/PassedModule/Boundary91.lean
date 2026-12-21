import W09
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

theorem Stage.boundary91_absent {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoidU : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)

    (absent : ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some none)).family.B,
      ¬ (s.actualLabels h (some none)).family.valid b)
    (cost : Fin n → ℕ)
    (checked : ∀ i d, (s.actualLabels h (some (some i))).family.occurs d → d ≤ cost i)
    (pool : Finset (Fin m)) (l : ℕ) :
    ∃ i : Fin n,
      let child := (s.actualLabels h (some (some i))).family
      ∃ base, child.valid base ∧
      ∃ emb : Fin m ↪ child.points base,
      ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points base),
        (∀ x j, samples x j = emb (x j).val) ∧
        Fintype.card (Fin l → ↥pool) ≤ cost i ^ l := by
  let cap : Option (Fin n) → ℕ := fun e => Option.elim e 0 cost
  have bounds : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ cap e := by
    intro e d hd
    cases e with
    | none =>
      obtain ⟨y,hy,_⟩ := hd
      exact (absent y hy).elim
    | some i => exact checked i d hd
  obtain ⟨e,base,valid,emb,samples,coord,small,_⟩ :=
    s.w09_actual_child_samples h points hb sub avoidU cap bounds pool l
  cases e with
  | none => exact (absent base valid).elim
  | some i => exact ⟨i,base,valid,emb,samples,coord,small⟩
theorem Stage.boundary91_none {K : Type} [Field K] {a : Ranked K} {m : ℕ}
    (s : Stage a 0) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W 0)} (sub : s.V 0 ⊆ U)
    (avoidU : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)

    (B : ℕ)
    (checked : ∀ d, (s.actualLabels h (some none)).family.occurs d → d ≤ B)
    (pool : Finset (Fin m)) (l : ℕ) :
    let child := (s.actualLabels h (some none)).family
    ∃ base, child.valid base ∧
    ∃ emb : Fin m ↪ child.points base,
    ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points base),
      (∀ x j, samples x j = emb (x j).val) ∧
      Fintype.card (Fin l → ↥pool) ≤ B ^ l := by
  have bounds : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ B := by
    intro e
    cases e with
    | none => exact checked
    | some i => exact Fin.elim0 i
  obtain ⟨e,base,valid,emb,samples,coord,small,_⟩ :=
    s.w09_actual_child_samples h points hb sub avoidU (fun _ => B) bounds pool l
  cases e with
  | none => exact ⟨base,valid,emb,samples,coord,small⟩
  | some i => exact Fin.elim0 i

#print axioms Stage.boundary91_absent
#print axioms Stage.boundary91_none
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
