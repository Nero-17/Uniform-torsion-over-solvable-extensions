import Q473StrataSameK

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem relativeSmoothPatchRefinement {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (U : a.family.B.Opens) (live : Nonempty U) (aff : IsAffineOpen U)
    (smooth : Smooth (a.family.rebase U.ι).π) :
    ∃ (b : Ranked k) (c : Smaller rank a) (V : b.family.B.Opens)
      (z : Ranked k) (w : Smaller rank b),
      b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧
      c.val.family = a.family.closedRebase ⟨(U : Set ↥a.family.B)ᶜ,U.isOpen.isClosed_compl⟩ ∧
      AtlasLocal c.val ∧ Nonempty V ∧ IsAffineOpen V ∧
      z.family = b.family.rebase V.ι ∧ z.r = a.r ∧ z.d = a.d ∧
      AtlasRegular z ∧ Smooth z.family.t ∧ Smooth z.family.π ∧
      Smooth (z.family.π ≫ z.family.t) ∧
      topologicalKrullDim ↥((U : Set ↥a.family.B)ᶜ) < D ∧
      topologicalKrullDim ↥((V : Set ↥b.family.B)ᶜ) < D ∧
      w.val.family = b.family.closedRebase ⟨(V : Set ↥b.family.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      AtlasLocal w.val := by
  obtain ⟨b,eq,hr,hd,reg⟩ := atlasBaseOpen a ha U aff
  have ne : (U : Set a.family.B).Nonempty := by obtain ⟨x⟩ := live; exact ⟨_,x.property⟩
  let c := a.closedOpenChild U D lt dim ne
  have ec := a.closedOpenChild_family U D lt dim ne
  have drop := complement_dim_lt dim U.isOpen ne
  have hc : AtlasLocal c.val := ha.closed _ ec drop
  have ib : IsIntegral b.family.B := by rw [eq]; exact inferInstanceAs (IsIntegral U)
  have sb : Smooth b.family.π := by rw [eq]; exact smooth
  have db : topologicalKrullDim b.family.B ≤ D := by
    rw [eq]
    exact U.ι.isEmbedding.isInducing.topologicalKrullDim_le.trans dim
  obtain ⟨V,z,w,nv,av,ez,rz,dz,gz,st,sp,sc,dv,ew,hw⟩ :=
    shrinkSmoothFamilyBase b reg.toLocal db (by rw [hd]; exact lt)
  exact ⟨b,c,V,z,w,eq,hr,hd,ec,hc,nv,av,ez,rz.trans hr,dz.trans hd,
    gz,st,sp,sc,drop,dv,ew,hw⟩

#print axioms relativeSmoothPatchRefinement
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
