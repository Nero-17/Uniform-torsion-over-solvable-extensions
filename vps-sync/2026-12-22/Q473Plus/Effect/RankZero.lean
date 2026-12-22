import Q473Plus.Effect.RankedTower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (A : Ranked K)

theorem empty_split (zero : A.r = 0 ∨ A.d = 0) :
    ∀ k, A.family.occurs k →
      Represents (fun c : Smaller rank A => c.val.family.occurs) (.finite 0) k := by
  rintro k ⟨b,hb,⟨s⟩⟩
  apply Represents.finite
  by_contra! hk
  have nonneg (T : Type) [TopologicalSpace T] (x : T) : 0 ≤ topologicalKrullDim T := by
    letI : Nonempty T := ⟨x⟩
    letI : Nonempty (TopologicalSpace.IrreducibleCloseds T) := ⟨⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  rcases zero with hzero | hzero
  · let x := s ⟨0,hk⟩
    have e : A.family.π (x.val (IsLocalRing.closedPoint K)) = b (IsLocalRing.closedPoint K) := by
      change (x.val ≫ A.family.π) _ = _
      rw [x.property.1]
    have h := A.fibre_dim _ hb.2
    exact (not_lt_of_ge (nonneg ↥(Subtype.val ⁻¹' A.family.total : Set ↥(A.family.π ⁻¹' {b (IsLocalRing.closedPoint K)})) ⟨⟨_,e⟩,x.property.2⟩)) (by simpa [hzero] using h)
  · exact (not_lt_of_ge (nonneg ↥A.family.base ⟨_,hb.2⟩)) (by simpa [hzero] using A.base_dim)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
