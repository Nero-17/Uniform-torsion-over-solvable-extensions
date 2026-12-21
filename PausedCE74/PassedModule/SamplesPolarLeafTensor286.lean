import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafTensor286 {M : Type} [Field M] {a : ℕ} (l : ℕ)
    (P : (Fin a → M) → Prop) (f : Fin a → Polynomial M)
    (nz : ∀ i, f i ≠ 0) (root : ∀ y, P y → ∀ i, (f i).eval (y i) = 0) :
    ∃ e : (Fin l → {y // P y}) ≃ {v : Fin l × Fin a → M // ∀ k, P (fun i => v (k,i))},
      ∀ s (j : Fin l × Fin a), f j.2 ≠ 0 ∧ (f j.2).eval ((e s).val j) = 0 := by
  let e : (Fin l → {y // P y}) ≃ {v : Fin l × Fin a → M // ∀ k, P (fun i => v (k,i))} :=
    { toFun := fun s => ⟨fun j => (s j.1).val j.2,fun k => (s k).property⟩
      invFun := fun v k => ⟨fun i => v.val (k,i),v.property k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e,fun s j => ⟨nz j.2,root _ (s j.1).property j.2⟩⟩

#print axioms polarLeafTensor286
end Q473Plus.Effect.Payload
