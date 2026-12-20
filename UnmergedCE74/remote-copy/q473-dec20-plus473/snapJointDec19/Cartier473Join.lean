import B1169
import Cartier473Stalk
import Cartier473Support

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem cartier_on_charts (X : Scheme.{0}) (I H : X.IdealSheafData)
    (N : ℕ) (hN : 0 < N) (heq : I ^ (2 * N) = H)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (charts : ∀ p : X, ∃ U : X.affineOpens, p ∈ U.1 ∧
      ∃ s : Γ(X, U.1), H.ideal U = Ideal.span {s})
    (regular : ∀ (U : X.Opens) (s : Γ(X, U)) (D : Set X), Dense D →
      (∀ y : X, y ∈ D → ∀ hy : y ∈ U, IsUnit (X.presheaf.germ U y hy s)) →
      ∀ (x : X) (hx : x ∈ U), Function.Injective
        (fun t : X.presheaf.stalk x => X.presheaf.germ U x hx s * t))
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  obtain ⟨U, hu, s, hs⟩ := charts p
  apply Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local _
    (2 * N) (by omega) (X.presheaf.germ U.1 p hu s)
  · exact regular U.1 s _ (dense_off_support X H avoids) (unit_off_support X H U s hs) p hu
  · exact I.cartier473_germ_pow_span (U := U) (V := V) hu hp (2 * N) s
      (by rw [heq, hs])

end Cartier473
