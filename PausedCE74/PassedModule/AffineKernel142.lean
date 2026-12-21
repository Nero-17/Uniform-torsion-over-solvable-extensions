import OpenGlue135
import Thickening135
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.IdealSheafData
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem affineKernel142 {X : Scheme.{0}} (I : X.IdealSheafData) (n : ℕ)
    (U : X.Opens) {κ : Type} (W : κ → X.affineOpens)
    (sub : ∀ j, (W j).1 ≤ U) (cov : U ≤ iSup (fun j => (W j).1))
    (a : Γ(X,U)) :
    a ∈ RingHom.ker ((I ^ n).subschemeι.app U).hom ↔
      ∀ j, (X.presheaf.map (homOfLE (sub j)).op).hom a ∈ (I.ideal (W j)) ^ n := by
  let f := (I ^ n).subschemeι
  let Y := (I ^ n).subscheme
  let V := fun j => f ⁻¹ᵁ (W j).1
  have hv : ∀ j, V j ≤ f ⁻¹ᵁ U := fun j _ hx => sub j hx
  have hc : f ⁻¹ᵁ U ≤ iSup V := by
    intro x hx
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov hx)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩
  have test (j : κ) :
      (X.presheaf.map (homOfLE (sub j)).op).hom a ∈ (I.ideal (W j)) ^ n ↔
      (Y.presheaf.map (homOfLE (hv j)).op).hom ((f.app U).hom a) = 0 := by
    have hk : RingHom.ker (f.app (W j).1).hom = (I.ideal (W j)) ^ n := by
      unfold f
      rw [← (I ^ n).subschemeι.ker_apply (W j), ker_subschemeι]
      rfl
    rw [← hk, RingHom.mem_ker]
    have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (f.naturality (homOfLE (sub j)).op)) a
    exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
  rw [RingHom.mem_ker]
  constructor
  · intro h j
    apply (test j).mpr
    change (f.app U).hom a = 0 at h
    rw [h, map_zero]
  · intro h
    apply openDetect135 (f ⁻¹ᵁ U) V hv hc
    intro j
    rw [map_zero]
    exact (test j).mp (h j)
end Cartier473
