import T09

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.ordered_subpool_T09 {K : Type} [Field K] {a : Ranked K}
    {n m : ℕ} (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (pool : Finset (Fin m))
    (terminal : ∀ xs : List ↥pool, xs.length = n →
      ¬ a.family.powers.good s.V points (xs.map (fun x => x.val.val)).reverse)
    (M : Option (Fin n) → ℕ)
    (bounded : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ M e)
    (l : ℕ) (samples : Finset (Fin l → Fin m))
    (inside : ∀ x ∈ samples, ∀ i, x i ∈ pool) :
    samples.card ≤ (Finset.univ.sup M) ^ l := by
  let emb : ↥samples ↪ (Fin l → ↥pool) :=
    { toFun := fun x i => ⟨x.val i, inside x.val x.property i⟩
      inj' := by
        intro x y eq
        apply Subtype.ext
        funext i
        exact congrArg (fun f : Fin l → ↥pool => (f i).val) eq }
  have bound := s.subpool_maximal_prefix_T09 h points hb pool terminal M bounded l
  rw [← Fintype.card_coe samples]
  exact (Fintype.card_le_of_injective emb emb.injective).trans bound

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
