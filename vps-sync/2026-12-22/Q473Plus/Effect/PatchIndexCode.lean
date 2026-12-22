import Q473Plus.Effect.EncodedPatches

namespace Q473Plus.Effect.Payload
variable {I : Type} {l : ℕ} (d : Fin l ≃ I) (r : I → ℕ)

def firstPatchCode (sizes : Fin l → ℕ) (h : Nonempty (Σ q, Fin (sizes q))) :
    Σ q, Fin (sizes q) := by
  let decode := Encodable.decode (α := Σ q, Fin (sizes q))
  have hit : ∃ k : ℕ, (decode k).isSome = true := by
    obtain ⟨j⟩ := h
    exact ⟨Encodable.encode j, by simp [decode]⟩
  exact (decode (Nat.find hit)).get (Nat.find_spec hit)

theorem firstPatchCode_eq (h : Nonempty (Σ i, Fin (r i))) :
    firstPatch d r h = patchEquiv d r
      (firstPatchCode (fun q => r (d q)) (h.map (patchEquiv d r).symm)) := by
  let decode := Encodable.decode (α := Σ q, Fin (r (d q)))
  let hit := fun k => (decode k).isSome = true
  have hit' : ∃ k, hit k := by
    obtain ⟨j⟩ := h.map (patchEquiv d r).symm
    exact ⟨Encodable.encode j, by unfold hit decode; rw [Encodable.encodek]; rfl⟩
  have transfer (k : ℕ) : ((decode k).map (patchEquiv d r)).isSome = true ↔ hit k := by
    simp [hit]
  have hh : ∃ k, ((decode k).map (patchEquiv d r)).isSome = true :=
    ⟨Nat.find hit', (transfer _).mpr (Nat.find_spec hit')⟩
  have equal : Nat.find hh = Nat.find hit' :=
    le_antisymm (Nat.find_min' hh ((transfer _).mpr (Nat.find_spec hit')))
      (Nat.find_min' hit' ((transfer _).mp (Nat.find_spec hh)))
  unfold firstPatch firstPatchCode
  dsimp only
  have dec (k : ℕ) : @Encodable.decode _ (patchEncodable d r) k =
      Option.map (patchEquiv d r) (decode k) := by
    unfold decode patchEncodable Encodable.ofEquiv Encodable.ofLeftInverse Encodable.ofLeftInjection
    change ((Encodable.decode (α := Σ q, Fin (r (d q))) k).bind (some ∘ (patchEquiv d r))) = _
    cases Encodable.decode (α := Σ q, Fin (r (d q))) k <;> rfl
  simp only [dec, Option.get_map]
  congr 1
  apply Option.get_inj.mpr
  congr 1
end Q473Plus.Effect.Payload
