import RankUnit

namespace Cartier473

/-- Extension of a divisor frame when its equation stays regular on the
new fibre. The resulting frame agrees on every scalar from the source. -/
theorem frame07 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (J : Ideal R) (e : R ≃ₗ[R] J)
    (eval : ∀ t, (e t : R) = (e 1 : R) * t)
    (reg : Function.Injective (fun t : S => f (e 1 : R) * t)) :
    ∃ E : S ≃ₗ[S] ↥(Ideal.map f J),
      (∀ t : S, (E t : S) = f (e 1 : R) * t) ∧
      ∀ t : R, (E (f t) : S) = f (e t : R) := by
  have gen : J = Ideal.span {(e 1 : R)} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨t, ht⟩ := e.surjective ⟨x, hx⟩
      exact Ideal.mem_span_singleton.mpr
        ⟨t, (congrArg (fun z : J => (z : R)) ht).symm.trans (eval t)⟩
    · apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact (e 1).property
  have mapped : Ideal.map f J = Ideal.span {f (e 1 : R)} := by
    calc
      Ideal.map f J = Ideal.map f (Ideal.span {(e 1 : R)}) := congrArg (Ideal.map f) gen
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  obtain ⟨E, he⟩ := regularIdealFrame _ _ mapped reg
  refine ⟨E, he, ?_⟩
  intro t
  rw [he, eval t, map_mul]

end Cartier473
