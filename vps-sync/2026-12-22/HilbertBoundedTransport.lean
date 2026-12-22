import HilbertBoundedCode

namespace Q473Plus.Effect.Payload.HilbertBoundedCode
open Matrix

variable {I L : Type} [Field L] {arity : I → Type} {n r : ℕ}
    (R : (Fin n → L) → ∀ i, Set (arity i → Fin r → L))
    (valid : (Fin n → L) → Prop)

theorem frameCode_iff (inj : Set.InjOn R {x | valid x})
    (x : Fin n → L) (s : ∀ i, Set (arity i → Fin r → L)) :
    hilbertFrameCode (code R valid) x s ↔ valid x ∧ R x = s := by
  constructor
  · rintro ⟨hs, rfl⟩
    exact ⟨legal R valid ⟨s, hs⟩, readback R valid ⟨s, hs⟩⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, encode_of_valid R valid inj x hx⟩

theorem transport (inj : Set.InjOn R {x | valid x})
    (A : Matrix (Fin r) (Fin r) L) (x z : Fin n → L) :
    hilbertConeTransport (hilbertFrameCode (code R valid)) A x z ↔
      valid x ∧ valid z ∧ hilbertPush (fun v => A *ᵥ v) (R x) = R z := by
  constructor
  · rintro ⟨s, hx, hz⟩
    obtain ⟨vx, rfl⟩ := (frameCode_iff R valid inj x s).mp hx
    obtain ⟨vz, h⟩ := (frameCode_iff R valid inj z _).mp hz
    exact ⟨vx, vz, h.symm⟩
  · rintro ⟨vx, vz, h⟩
    exact ⟨R x, (frameCode_iff R valid inj x _).mpr ⟨vx, rfl⟩,
      (frameCode_iff R valid inj z _).mpr ⟨vz, h.symm⟩⟩

end Q473Plus.Effect.Payload.HilbertBoundedCode
