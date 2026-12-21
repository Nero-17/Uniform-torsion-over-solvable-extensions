import CommonSmoothOpen
import SearchOpenTransfer

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem shrinkSmoothFamilyBase {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    [Smooth a.family.π] :
    ∃ (V : a.family.B.Opens) (b : Ranked k) (c : Smaller rank a),
      Nonempty V ∧ IsAffineOpen V ∧ b.family = a.family.rebase V.ι ∧
      b.r = a.r ∧ b.d = a.d ∧ AtlasRegular b ∧ Smooth b.family.t ∧
      Smooth b.family.π ∧ Smooth (b.family.π ≫ b.family.t) ∧
      topologicalKrullDim ↥((V : Set ↥a.family.B)ᶜ) < D ∧
      c.val.family = a.family.closedRebase ⟨(V : Set ↥a.family.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      AtlasLocal c.val := by
  have := ha.t
  have dom : IsDominant a.family.t := by
    constructor
    intro x
    obtain ⟨b⟩ := (inferInstance : Nonempty a.family.B)
    exact subset_closure ⟨b,Subsingleton.elim _ _⟩
  obtain ⟨V,nv,aff,sm⟩ := (dominant_nonempty_smooth a.family.t
    (𝟙 (Spec (CommRingCat.of k)))).mp dom
  have ne : (V : Set a.family.B).Nonempty := by obtain ⟨x⟩ := nv; exact ⟨_,x.property⟩
  obtain ⟨b,eq,hr,hd,reg⟩ := atlasBaseOpen a ha V aff
  have st : Smooth b.family.t := by rw [eq]; exact sm
  have sp : Smooth b.family.π := by
    rw [eq]
    exact inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.fst V.ι a.family.π))
  let c := a.closedOpenChild V D lt dim ne
  have ec := a.closedOpenChild_family V D lt dim ne
  have drop := complement_dim_lt dim V.isOpen ne
  have hc : AtlasLocal c.val := ha.closed _ ec drop
  exact ⟨V,b,c,nv,aff,eq,hr,hd,reg,st,sp,inferInstance,drop,ec,hc⟩

#print axioms shrinkSmoothFamilyBase
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
