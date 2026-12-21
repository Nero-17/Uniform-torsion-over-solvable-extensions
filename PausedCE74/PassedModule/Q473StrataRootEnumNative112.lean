import Mathlib
namespace Q473Plus.Effect.FiniteProof
theorem rootEnumNative112 (K : Type) [Field K] [CharZero K]
    [Encodable K] : Nonempty (ℕ ≃ (Fin 1 → K)) := by
  let f : ℕ ↪ (Fin 1 → K) :=
    ⟨fun n _ => (n : K), by
      intro m n h
      have he : (m : K) = (n : K) := congrFun h 0
      exact Nat.cast_injective he⟩
  let g : (Fin 1 → K) ↪ ℕ :=
    ⟨fun x => Encodable.encode (x 0), by
      intro x y h
      have he : x 0 = y 0 := Encodable.encode_injective h
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact he⟩
  obtain ⟨e, he⟩ := Function.Embedding.schroeder_bernstein f.injective g.injective
  exact ⟨Equiv.ofBijective e he⟩
end Q473Plus.Effect.FiniteProof
