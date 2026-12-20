import Mathlib
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens) (s : Γ(X,U))

theorem preimage_basicOpen_empty_iff [IsReduced Y] :
    f ⁻¹ᵁ X.basicOpen s = ⊥ ↔ f.app U s = 0 := by
  rw [Scheme.preimage_basicOpen,basicOpen_eq_bot_iff]

theorem closedSupport_zero [IsReduced Y]
    (h : Set.range f ⊆ (X.basicOpen s : Set X)ᶜ) : f.app U s = 0 := by
  apply (preimage_basicOpen_empty_iff f U s).mp
  apply bot_unique
  intro y hy
  exact (h (Set.mem_range_self y) hy).elim

open Scheme.IdealSheafData
open scoped QuotientGroup
theorem vanishingSubscheme_reduced (Z : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (vanishingIdeal Z).subscheme := by
  refine @AlgebraicGeometry.IsReduced.of_openCover _
    (vanishingIdeal Z).subschemeCover.openCover ?_
  intro V
  change X.affineOpens at V
  change AlgebraicGeometry.IsReduced
    (Spec (CommRingCat.of (Γ(X,V.1) ⧸ (vanishingIdeal Z).ideal V)))
  rw [affine_isReduced_iff]
  change _root_.IsReduced (Γ(X,V.1) ⧸ (vanishingIdeal Z).ideal V)
  rw [← Ideal.isRadical_iff_quotient_reduced,vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

noncomputable def closedSupportIdeal : X.IdealSheafData :=
  vanishingIdeal (⟨(X.basicOpen s : Set X)ᶜ,(X.basicOpen s).isOpen.isClosed_compl⟩ :
    TopologicalSpace.Closeds X)

theorem closedSupport_range :
    Set.range (closedSupportIdeal U s).subschemeι = (X.basicOpen s : Set X)ᶜ := by
  rw [range_subschemeι,closedSupportIdeal,coe_support_vanishingIdeal]
  rfl

theorem closedSupport_reduced :
    AlgebraicGeometry.IsReduced (closedSupportIdeal U s).subscheme :=
  vanishingSubscheme_reduced _

theorem closedSupport_app :
    (closedSupportIdeal U s).subschemeι.app U s = 0 := by
  have := closedSupport_reduced U s
  exact closedSupport_zero _ U s (closedSupport_range U s).le

end Q473Plus.Effect.Payload
