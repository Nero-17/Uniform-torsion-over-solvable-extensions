import Q473HilbertMatrixInverseEntries
namespace Q473Plus.Effect.Payload
theorem hilbertUnitOrbitEntries473 {K : Type} [Field K] {r : ℕ}
    (transport : Matrix (Fin r) (Fin r) K → Prop) :
    (∃ U : (Matrix (Fin r) (Fin r) K)ˣ, transport U.val) ↔
      ∃ A B : Matrix (Fin r) (Fin r) K,
        (∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0) ∧
        (∀ i j, (∑ k, B i k * A k j) = if i = j then 1 else 0) ∧
        transport A := by
  constructor
  · intro h
    obtain ⟨A, B, hAB, hBA, hA⟩ := (hilbertUnitOrbit473 transport).mp h
    obtain ⟨h₁, h₂⟩ := (hilbertMatrixInverseEntries473 A B).mp ⟨hAB, hBA⟩
    exact ⟨A, B, h₁, h₂, hA⟩
  · rintro ⟨A, B, h₁, h₂, hA⟩
    obtain ⟨hAB, hBA⟩ := (hilbertMatrixInverseEntries473 A B).mpr ⟨h₁, h₂⟩
    obtain ⟨U, hu, _⟩ := hilbertMatrixUnit473 A B hAB hBA
    exact ⟨U, hu.symm ▸ hA⟩

#print axioms hilbertUnitOrbitEntries473

end Q473Plus.Effect.Payload
