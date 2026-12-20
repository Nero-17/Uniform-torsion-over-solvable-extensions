import GermDense04
import GermInj04

open AlgebraicGeometry TopologicalSpace

namespace Cartier473

theorem f01_chart_germ {X : Scheme.{0}} (H : X.IdealSheafData)
    (U : X.affineOpens) (s : Γ(X, U.1)) (eq : H.ideal U = Ideal.span {s})
    (hs : Function.Injective (fun t => s * t)) :
    Dense ((Subtype.val : ↥(U.1) → X) ⁻¹' ((H.support : Set X)ᶜ)) ∧
    ∀ (x : X) (hx : x ∈ U.1), Function.Injective (fun a : X.presheaf.stalk x => X.presheaf.germ U.1 x hx s * a) := by
  exact ⟨germ_dense04_chart H U s eq hs, fun x hx => germ_inj04 U s hs x hx⟩
end Cartier473
