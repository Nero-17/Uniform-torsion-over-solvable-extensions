import Mathlib

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem fixedPrefix_last_preimage {X : Type} {i : ℕ} (u : Fin i → X)
    (bad : Set (Fin (i+1) → X)) :
    (fun w : Fin (i+1) → X => w (Fin.last i)) ''
      (bad ∩ Set.range (fun x : X => Fin.snoc (α := fun _ => X) u x)) =
      (fun x : X => Fin.snoc (α := fun _ => X) u x) ⁻¹' bad := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw, y, rfl⟩, he⟩
    have h : y = x := by simpa using he
    rw [← h]
    exact hw
  · intro hx
    exact ⟨Fin.snoc (α := fun _ => X) u x, ⟨hx, x, rfl⟩, by simp⟩

theorem pool_prefix_count {X : Type} {i M : ℕ} (pool : Finset X) (u : Fin i → X)
    (bad : Set (Fin (i+1) → X))
    (inside : ∀ x ∈ pool, Fin.snoc (α := fun _ => X) u x ∈ bad)
    (bound : ∀ k, Nonempty (Fin k ↪ {x : X // Fin.snoc (α := fun _ => X) u x ∈ bad}) → k ≤ M) :
    pool.card ≤ M := by
  let e : Fin pool.card ↪ ↥pool := (Fintype.equivFinOfCardEq (Fintype.card_coe pool)).symm.toEmbedding
  let f : ↥pool ↪ {x : X // Fin.snoc (α := fun _ => X) u x ∈ bad} :=
    ⟨fun x => ⟨x.val, inside x.val x.property⟩, fun _ _ h => Subtype.ext (congrArg (fun z : {x : X // Fin.snoc (α := fun _ => X) u x ∈ bad} => z.val) h)⟩
  exact bound pool.card ⟨e.trans f⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
