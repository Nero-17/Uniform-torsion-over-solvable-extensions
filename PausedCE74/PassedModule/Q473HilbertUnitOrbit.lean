import Q473HilbertTrdegScaleUniversal
namespace Q473Plus.Effect.Payload

theorem hilbertUnitOrbit473 {L : Type} [Field L] {r : ℕ}
    (transport : Matrix (Fin r) (Fin r) L → Prop) :
    (∃ A : (Matrix (Fin r) (Fin r) L)ˣ, transport A.val) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧ transport A := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨A.val, A.inv, A.val_inv, A.inv_val, h⟩
  · rintro ⟨A, B, h, k, hA⟩
    exact ⟨⟨A, B, h, k⟩, hA⟩

#print axioms hilbertUnitOrbit473
end Q473Plus.Effect.Payload
