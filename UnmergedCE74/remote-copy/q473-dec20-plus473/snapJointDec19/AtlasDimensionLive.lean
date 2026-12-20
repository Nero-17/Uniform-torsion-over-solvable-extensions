import Q473Plus.Effect.LiveIndices

namespace Q473Plus.Effect.Payload
open MvPolynomial Atlas

theorem markedPair_live {L : Type} [Field L] [Encodable L] [DecidableEq L] {b : ℕ}
    (H : Fin b → List (Formula L (Fin b))) (j : Fin b) (x : Fin b → L)
    (hx : ∀ p ∈ H j, chartExpression x p = 0) : j ∈ liveIndices H := by
  rw [liveIndices, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    (nonemptyTest (H j)).property]
  intro ht
  have le : equationIdeal (H j) ≤ RingHom.ker (aeval (R := L) x).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact RingHom.mem_ker.mpr ((expression_aeval x u).trans (hx u hu))
  rw [ht] at le
  have hz : aeval (R := L) x 1 = 0 := RingHom.mem_ker.mp (le Submodule.mem_top)
  exact one_ne_zero ((map_one _).symm.trans hz)

end Q473Plus.Effect.Payload
