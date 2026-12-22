import HilbertFrameTransport

namespace Q473Plus.Effect.Payload

variable {L I Y : Type} [Field L] {arity : I → Type} {r : ℕ}
    {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module L (V y)]

theorem hilbertSeparateCones (cones : ∀ y, ∀ i, Set (arity i → V y))
    (classify : ∀ y z (e : V y ≃ₗ[L] V z),
      hilbertPush (fun v => e v) (cones y) = cones z → y = z)
    (y z : Y) (a : V y ≃ₗ[L] (Fin r → L)) (b : V z ≃ₗ[L] (Fin r → L))
    (same : hilbertPush (fun v => a v) (cones y) =
      hilbertPush (fun v => b v) (cones z)) : y = z := by
  apply classify y z (a.trans b.symm)
  change hilbertPush ((fun v => b.symm v) ∘ (fun v => a v)) (cones y) = cones z
  rw [← hilbertPush_comp, same, hilbertPush_comp]
  funext i
  change (fun x : arity i → V z => fun j => b.symm (b (x j))) '' cones z i = cones z i
  simp

end Q473Plus.Effect.Payload
