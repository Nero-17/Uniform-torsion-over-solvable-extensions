import Q473Plus.Effect.OuterRequest

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

variable {Code : ℕ → Type} [∀ c, Encodable (Code c)]
    (trial : ∀ c, Code c → ℕ → Option RawRequest)

def targetTower : ℕ → Option RawRequest :=
  outerRequest fun c tag =>
    (Encodable.decode (α := Code c) tag.unpair.1).bind fun x => trial c x tag.unpair.2

theorem targetTower_pair (c : ℕ) (x : Code c) (j : ℕ) :
    targetTower trial (Nat.pair c (Nat.pair (Encodable.encode x) j)) = trial c x j := by
  unfold targetTower outerRequest
  rw [Nat.unpair_pair]
  change (Encodable.decode (α := Code c) (Nat.pair (Encodable.encode x) j).unpair.1).bind
    (fun y => trial c y (Nat.pair (Encodable.encode x) j).unpair.2) = trial c x j
  simp

theorem targetTower_iff (b : RawRequest) :
    (∃ tag, targetTower trial tag = some b) ↔ ∃ c x j, trial c x j = some b := by
  constructor
  · unfold targetTower
    rw [outerRequest_iff]
    rintro ⟨c, tag, h⟩
    obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨c, x, tag.unpair.2, hx⟩
  · rintro ⟨c, x, j, h⟩
    exact ⟨_, (targetTower_pair trial c x j).trans h⟩

theorem targetTower_sound (good : RawRequest → Prop)
    (sound : ∀ c x j b, trial c x j = some b → good b)
    (tag : ℕ) (b : RawRequest) (h : targetTower trial tag = some b) : good b := by
  obtain ⟨c, x, j, hx⟩ := (targetTower_iff trial b).mp ⟨tag, h⟩
  exact sound c x j b hx

theorem targetTower_complete (good : RawRequest → Prop)
    (complete : ∀ b, good b → ∃ c x j, trial c x j = some b)
    (b : RawRequest) (h : good b) : ∃ tag, targetTower trial tag = some b :=
  (targetTower_iff trial b).mpr (complete b h)

theorem targetTower_exists (hit : ∃ c x j b, trial c x j = some b) :
    ∃ tag b, targetTower trial tag = some b := by
  obtain ⟨c, x, j, b, h⟩ := hit
  exact ⟨_, b, (targetTower_pair trial c x j).trans h⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

