import Q473Plus.Effect.NonDomBase
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (A : Ranked K)

theorem nonDomZeroNoOccurs [IrreducibleSpace A.family.B]
    (dim : topologicalKrullDim A.family.B ≤ 0) (hn : ¬ IsDominant A.family.π)
    {k : ℕ} (hk : 0 < k) : ¬ A.family.occurs k := by
  intro h
  have drop := A.imageBaseDim (d := 0) (by simpa using dim) hn
  rw [Nat.cast_zero] at drop
  obtain ⟨b,_,_⟩ := A.family.imageBaseOccurs hk h
  let x : (A.family.closedRebase A.family.imageBase).B := b (IsLocalRing.closedPoint K)
  apply (not_le.mpr drop)
  apply Order.krullDim_nonneg_iff.mpr
  exact ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

#print axioms nonDomZeroNoOccurs
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
