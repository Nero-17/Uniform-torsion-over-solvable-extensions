import Q473Plus.Effect.GateRequest

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable (trial : ℕ → ℕ → Option RawRequest)

def outerRequest (tag : ℕ) : Option RawRequest :=
  trial tag.unpair.1 tag.unpair.2

theorem outerRequest_iff (b : RawRequest) :
    (∃ tag, outerRequest trial tag = some b) ↔ ∃ i j, trial i j = some b := by
  constructor
  · rintro ⟨tag, h⟩
    exact ⟨tag.unpair.1, tag.unpair.2, h⟩
  · rintro ⟨i, j, h⟩
    exact ⟨Nat.pair i j, by simpa only [outerRequest, Nat.unpair_pair] using h⟩

theorem outerRequest_sound (good : RawRequest → Prop)
    (sound : ∀ i j b, trial i j = some b → good b) :
    ∀ tag b, outerRequest trial tag = some b → good b :=
  fun tag => sound tag.unpair.1 tag.unpair.2

theorem outerRequest_exists (hit : ∃ i j b, trial i j = some b) :
    ∃ tag b, outerRequest trial tag = some b := by
  obtain ⟨i, j, b, h⟩ := hit
  exact ⟨Nat.pair i j, b, by simpa only [outerRequest, Nat.unpair_pair] using h⟩

theorem outerRequest_computable (h : Computable₂ trial) :
    Computable (outerRequest trial) :=
  Computable.comp (f := Function.uncurry trial) (g := Nat.unpair) h Computable.unpair

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

