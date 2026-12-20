import Mathlib

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData) {U V : X.affineOpens} {x : X}

set_option backward.isDefEq.respectTransparency false in
theorem cartier473_germ_of_le (h : U ≤ V) (hx : x ∈ U.1) :
    Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ V.1 x (h hx)).hom (I.ideal V) := by
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (fun k : Γ(X, V) ⟶ X.presheaf.stalk x =>
    Ideal.map k.hom (I.ideal V))
    (X.presheaf.germ_res (homOfLE (show U.1 ≤ V.1 from h)) x hx)

theorem cartier473_germ_eq (hxU : x ∈ U.1) (hxV : x ∈ V.1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.1 : Set X) ∩ (V.1 : Set X) from ⟨hxU, hxV⟩)
      (U.1.isOpen.inter V.1.isOpen)
  have hWU : (⟨W, hW⟩ : X.affineOpens) ≤ U := fun _ hw => (hsub hw).1
  have hWV : (⟨W, hW⟩ : X.affineOpens) ≤ V := fun _ hw => (hsub hw).2
  exact (I.cartier473_germ_of_le hWU hxW).symm.trans (I.cartier473_germ_of_le hWV hxW)

set_option backward.isDefEq.respectTransparency false in
theorem cartier473_germ_pow_span (hxU : x ∈ U.1) (hxV : x ∈ V.1)
    (n : ℕ) (s : Γ(X, U)) (hs : (I ^ n).ideal U = Ideal.span {s}) :
    (Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)) ^ n =
      Ideal.span {(X.presheaf.germ U.1 x hxU).hom s} := by
  rw [I.cartier473_germ_eq (U := V) (V := U) hxV hxU, ← Ideal.map_pow]
  change Ideal.map (X.presheaf.germ U.1 x hxU).hom ((I ^ n).ideal U) = _
  rw [hs, Ideal.map_span, Set.image_singleton]

end AlgebraicGeometry.Scheme.IdealSheafData
