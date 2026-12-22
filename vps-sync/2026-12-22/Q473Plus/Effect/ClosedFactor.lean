import Mathlib
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem closed_factor {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i] (h : Set.range f ⊆ Set.range i) :
    ∃ k : Y ⟶ Z, k ≫ i = f := by
  have le : i.ker ≤ f.ker := by
    apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
    intro U s hs
    have hi : i.app U s = 0 := i.ideal_ker_le U hs
    change f.app U s = 0
    apply eq_zero_of_basicOpen_eq_bot
    rw [← Scheme.preimage_basicOpen]
    apply bot_unique
    intro y hy
    obtain ⟨z,hz⟩ := h ⟨y,rfl⟩
    have hz' : z ∈ i ⁻¹ᵁ X.basicOpen s := by
      change i z ∈ X.basicOpen s
      rw [hz]
      exact hy
    rw [Scheme.preimage_basicOpen,hi,Scheme.basicOpen_zero] at hz'
    exact hz'
  exact ⟨IsClosedImmersion.lift i f le, IsClosedImmersion.lift_fac i f le⟩

end Q473Plus.Effect.Payload
