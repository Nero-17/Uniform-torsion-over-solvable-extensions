import GermInj04

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem inj05 {X : Scheme.{0}} (U : X.Opens) (s : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U), Function.Injective
      (fun a : X.presheaf.stalk x => X.presheaf.germ U x hx s * a)) :
    Function.Injective (fun a => s * a) := by
  intro a b hab
  apply TopCat.Presheaf.section_ext X.sheaf U a b
  intro x hx
  apply hs x hx
  have h := congrArg (fun t : Γ(X, U) => X.presheaf.germ U x hx t) hab
  change X.presheaf.germ U x hx (s * a) = X.presheaf.germ U x hx (s * b) at h
  rw [map_mul, map_mul] at h
  exact h

theorem affine_inj_iff05 {X : Scheme.{0}} (U : X.affineOpens) (s : Γ(X, U.1)) :
    Function.Injective (fun a => s * a) ↔
      ∀ (x : X) (hx : x ∈ U.1), Function.Injective
        (fun a : X.presheaf.stalk x => X.presheaf.germ U.1 x hx s * a) :=
  ⟨germ_inj04 U s, inj05 U.1 s⟩

end Cartier473
