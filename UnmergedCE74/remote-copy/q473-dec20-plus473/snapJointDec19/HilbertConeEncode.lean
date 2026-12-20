import HilbertFrameAction

namespace Q473Plus.Effect.Payload

namespace HilbertConeEncode

variable {I V L : Type} [Field L] [AddCommGroup V] [Module L V]
    {arity : I → Type} {r n : ℕ}
    (cones : ∀ i, Set (arity i → V))
    {admissible : (∀ i, Set (arity i → Fin r → L)) → Prop}
    (code : {s // admissible s} ↪ (Fin n → L))
    (legal : ∀ a : V ≃ₗ[L] (Fin r → L), admissible (hilbertPush (fun v => a v) cones))

def f (a : V ≃ₗ[L] (Fin r → L)) : Fin n → L :=
  code ⟨hilbertPush (fun v => a v) cones, legal a⟩

theorem rep (a : V ≃ₗ[L] (Fin r → L)) :
    hilbertFrameCode code (f cones code legal a) (hilbertPush (fun v => a v) cones) :=
  ⟨legal a, rfl⟩

theorem readback {x : Fin n → L} {s t : ∀ i, Set (arity i → Fin r → L)}
    (hs : hilbertFrameCode code x s) (ht : hilbertFrameCode code x t) : s = t := by
  obtain ⟨_, hx⟩ := hs
  obtain ⟨_, hy⟩ := ht
  exact congrArg Subtype.val (code.injective (hx.trans hy.symm))

theorem readback_injective (decode : Set.range code → {s // admissible s})
    (roundtrip : ∀ x, code (decode x) = x.val) :
    Function.Injective (fun x => (decode x).val) := by
  intro x y h
  exact Subtype.ext ((roundtrip x).symm.trans
    ((congrArg code (Subtype.ext h)).trans (roundtrip y)))

end HilbertConeEncode
end Q473Plus.Effect.Payload
